import Gln.GaussianModel.ArthurParameters.TraceBound.CycleTests

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Bound
open Cartan Word Chevalley Ground RamanujanBound Chow Trace _root_.ArthurParameters.Carrier
open scoped MatrixGroups LaurentSeries
variable {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} {𝔊 : Ground} {u w : List C.Node}
  {𝔖 : Setup G 𝔊 w} {E : Embedding 𝔖} (M : E.Moduli) (S : Side G 𝔊 w) {H : Type} [AddCommGroup H] [Module ℂ H] (ρ : Representation ℂ 𝔖.Γ H)

variable (𝔖) in
abbrev inclusion : 𝔖.Γ →* G.points 𝔊.F.K := Subgroup.inclusion 𝔖.lattice.le

def weight : Weight G (frobenius 𝔊) (𝔖.radius / 4) S.word (equivariant (base 𝔊) (inclusion 𝔖) ρ →ₗ[ℂ] M.cover.Test ρ) where
  app u := ∑ c : 𝔖.Site, (place M ρ c.γ).compl₁₂ (push (classify u M S c.γ)) (.proj (c.γ : Chamber G (base 𝔊)) ∘ₗ Submodule.subtype _)
  rat l r := by ext; simp [(classifies M S _ l).rat ρ r]
  same {u u' Y _ p f f' z} l l' m m' h o := LinearMap.ext fun _ => by
    have a (y c t) := (h y c t).1
    have b (y c t) : (frobenius 𝔊).Over u' S.word (f' y) := ((h y c t).2 0 (by omega)).symm.trans ((a y c t).trans (congrArg _ ((h y c t).2 _ le_rfl)))
    simp only [LinearMap.sum_apply, LinearMap.compl₁₂_apply, ← (classifies M S _ l).1.push_comp m (Trace.maps m a) o,
      ← (classifies M S _ l').1.push_comp m' (Trace.maps m' b) o]
    refine Finset.sum_congr rfl fun c _ => (((classifies M S c.γ l).comp m a).same ρ ((classifies M S c.γ l').comp m' b) 1 (fun y c t j le => ?_) o _).symm.trans (by simp)
    simpa [tail] using (mix_eq_iff (𝔖.lt (by have := 𝔖.roomy; omega))).2 ((h y c t).2 j ((length_side S).2 ▸ le)).symm

theorem weight_apply (z f) : (weight M S ρ).app u z f = ∑ c : 𝔖.Site, place M ρ c.γ (push (classify u M S c.γ) z) (f.1 c.γ) := by simp [weight]

theorem chamber_eq_iff {g h : G.points 𝔊.F.K} : (g : Chamber G (base 𝔊)) = h ↔ 𝔊.const 𝔊.k (g.1⁻¹ * h.1) ∈ G.I (𝔊.disc 𝔊.k) :=
  QuotientGroup.eq.trans (const_mem_I (base 𝔊) rfl (g⁻¹ * h).2).symm

theorem bijective_sites : Function.Bijective fun p : 𝔖.Γ × 𝔖.Site => inclusion 𝔖 p.1 • (p.2.γ : Chamber G (base 𝔊)) := by
  refine ⟨fun a b e => ?_, fun x => x.induction_on fun g => ?_⟩
  · have := Setup.Site.unique (c := a.2) (d := b.2) (b.1⁻¹ * a.1).2 (by simpa [mul_assoc] using chamber_eq_iff.1 e)
    exact Prod.ext (inv_mul_eq_one.1 (Subtype.ext this.2)).symm this.1
  obtain ⟨δ, m, c, h⟩ := 𝔖.exists_site g.2
  exact ⟨(⟨δ, m⟩, c), chamber_eq_iff.2 h⟩

variable (𝔊) in
theorem exists_digits : ∃ (J : Type) (_ : Fintype J) (a : J → 𝔊.F.O) (e : J ↪ 𝔊.k), Function.Bijective ((base 𝔊).res ∘ a) ∧
    (∀ j, Δ.res (algebraMap _ (𝔊.Δ 𝔊.k) (a j)) = e j) ∧ Finset.univ.map e.optionMap = (frobenius 𝔊).line := by
  let J := 𝔊.F.O ⧸ Ideal.span {(base 𝔊).t}
  have := Fintype.ofFinite J
  have eq : IsLocalRing.maximalIdeal _ = Ideal.span {(base 𝔊).t} := (irreducible_unif 𝔊.F.O).maximalIdeal_eq
  let r : J →+* 𝔊.k := Ideal.Quotient.lift _ (Δ.res.comp (algebraMap _ (𝔊.Δ 𝔊.k))) fun _ m => by
    obtain ⟨c, rfl⟩ : 𝔊.F.ϖ ∣ _ := Ideal.mem_span_singleton.1 m
    simp
  choose a h using Ideal.Quotient.mk_surjective (I := Ideal.span {(base 𝔊).t})
  have e (j) : Δ.res (algebraMap _ (𝔊.Δ 𝔊.k) (a j)) = r j := congrArg r (h j)
  have : (Ideal.span {(base 𝔊).t}).IsMaximal := by rw [← eq]; infer_instance
  refine ⟨J, ‹_›, a, ⟨r, letI := Ideal.Quotient.field (Ideal.span {(base 𝔊).t}); r.injective⟩, (funext h : _ ∘ a = id) ▸ Function.bijective_id, e,
    Finset.eq_of_subset_of_card_le (Finset.forall_mem_map.2 ?_) ?_⟩
  · rintro (_ | j) - <;> simp [Frob.mem_line, ← e, ← Δ.res_σ]
  rw [(frobenius 𝔊).prod_line.1, Finset.card_map, Finset.card_univ, Fintype.card_option, frobenius_q, Ground.q, 𝔊.ramified.q_eq, ← Nat.card_eq_fintype_card]
  exact congr(Nat.card (𝔊.F.O ⧸ $eq) + 1).le

theorem place_moved (l : u.length ≤ 𝔖.radius / 4) {g g' : G.points 𝔊.F.K} (δ) (e : (g' : Chamber G (base 𝔊)) = inclusion 𝔖 δ • (g : Chamber G (base 𝔊))) {z}
    (o : z ∈ OnHull Ends) (f) : place M ρ g' (push (classify u M S g') ((frobenius 𝔊).slice u S.word z)) (ρ δ f) =
      place M ρ g (push (classify u M S g) ((frobenius 𝔊).slice u S.word z)) f := by
  have one : (Mor.of (.id (G.B (u ++ S.word) 𝔊.k))).toFun = id := funext Variety.Map.pt_id
  have := transport M S ρ (g := g) (g' := g') l l (.of (.id _)) (map_one _) (by simp [one]) δ (by simpa using (chamber_eq_iff (h := inclusion 𝔖 δ * g)).1 e) o f
  rwa [one, push_id] at this

theorem place_prepend (l : u.length < 𝔖.radius / 4) (g : G.points 𝔊.F.K) (s) (h : SL(2, 𝔊.F.O)) {c} (e : h.map (Δ.res.comp (algebraMap _ (𝔊.Δ 𝔊.k))) = c) {z}
    (o : z ∈ OnHull Ends) (f) : place M ρ g (push (classify (s :: u) M S g) (push (prepend s _ c).toFun ((frobenius 𝔊).slice u S.word z))) (ρ 1 f) =
      place M ρ (g * rationalAffineRootSL2 G (base 𝔊) s h) (push (classify u M S (g * rationalAffineRootSL2 G (base 𝔊) s h)) ((frobenius 𝔊).slice u S.word z)) f := by
  have := 𝔖.roomy
  have len := (length_side S).2
  have fix : c.map (frob 𝔊) = c := by ext; simp [← e, ← Δ.res_σ]
  refine transport M S ρ (u' := s :: u) l.le l (prepend s _ c) (A := G.affineRootSL2 (𝔊.disc 𝔊.k) s.aff (teich 𝔊 (fun _ => c) 0)) ?_ (fun x cx j le => ?_) 1 ?_ o f
  · exact (hom_σ.generalLinearGroup_map_affineRootSL2 G ..).trans (congrArg _ ((congrFun (teich_σ _) 0).trans (congrArg (fun c => teich 𝔊 (fun _ => c) 0) fix)))
  · obtain ⟨m, rfl⟩ := exists_pt cx
    refine (congrArg (mix · ((prepend s _ c).toFun (Trace.pt G (u ++ S.word) m))) (add_right_comm u.length 1 j)).trans ?_
    rw [tail, prepend_pt, mix_pt (𝔖.lt (by omega)) (by simp; omega), mix_pt (𝔖.lt (by omega)) (by simp; omega)]
    exact congrArg _ (chain_first ..)
  simp only [Subgroup.coe_mul, OneMemClass.coe_one, map_mul, map_one, one_mul, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  rw [coe_panel_eq_affSL, Ground.const, hom_base.generalLinearGroup_map_affineRootSL2, ← map_inv, ← map_mul, affineRootSL2_mem_iwahori_iff, disc_t, Δ.dvd_iff, SL2.mul_apply, map_add, map_mul, map_mul]
  simp [Matrix.adjugate_fin_two, ← e, mul_comm]

theorem hecke : (weight M S ρ).Hecke (hops · (inclusion 𝔖) ρ) := fun s u l z o => LinearMap.ext fun f => by
  obtain ⟨J, _, a, e, bij, res, all⟩ := exists_digits 𝔊
  obtain ⟨T, h⟩ : ∃ T : Chamber G (base 𝔊) → H → _, ∀ (g : G.points _) f, T g f = place M ρ g (push (classify u M S g) ((frobenius 𝔊).slice u S.word z)) f :=
    ⟨fun y f => place M ρ y.out (push (classify u M S y.out) ((frobenius 𝔊).slice u S.word z)) (ρ 1 f), fun g => place_moved M S ρ l.le 1 (by simp) o⟩
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, weight_apply]
  refine Finset.sum_comm.trans <| .trans (Finset.sum_congr rfl fun c _ => ?_) <| (sum_near_chambers_symm s (c := fun c : 𝔖.Site => c.γ) bijective_sites
    (fun x y => T y (f.1 x)) fun δ x y => QuotientGroup.induction_on y fun g => ?_).trans (by simp [hops, heckeOperator_apply₂, h])
  · rw [← finsum_mem_eq_finite_toFinset_sum, ← finsum_mem_eq_of_bijOn _ (bijOn_chamber_panel_near bij c.γ) fun _ _ => rfl, finsum_mem_univ, finsum_eq_sum_of_fintype, ← all, Finset.sum_map]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h, ← place_prepend M S ρ l c.γ s _ (c := Trace.toward (e.optionMap j)) (by cases j <;> simp [toward, Trace.toward, res]) o, map_one, Module.End.one_apply]
    rfl
  rw [MulAction.Quotient.smul_mk, h, h, f.2]
  exact place_moved M S ρ l.le δ rfl o _

theorem kills {N d g} {v : Satake.Sub S.word → Satake.Frac ι} (l : N ≤ 𝔖.radius / 4) {f : equivariant (base 𝔊) (inclusion 𝔖) ρ}
    (K : ∀ (F M : Type) [AddCommGroup F] [Module ℂ F] [AddCommGroup M] [Module ℂ M] (T : Satake.Trace F M 𝔊.q N S.word) (f),
      Satake.IsForm 𝔊.q g T.B f → T.tr [] d (.of fun y _ => v y.2) f = 0) (form : Satake.IsForm 𝔊.q g (hop ·) f.1)
    {Y : Variety 𝔊.k} [Y.Projective] {p : Y.Point → Prop} (π : Mor Y (G.B S.word 𝔊.k)) (core : ∀ y, IsMax y → p y → ch S.word.length (π y) = ch 0 (π y))
    {Φ : 𝔖.Site → Y.Point → M.X.Point} (m : ∀ c, IsMap (hull p) (Φ c))
    (lies : ∀ c y, IsMax y → p y → ∃ z, Φ c y = (M.germ z).pt ∧ Lies S (fun j => 𝔊.const 𝔊.k c.γ.1 • mix j (π y)) z) {x} (o : x ∈ OnHull p)
    (h : HasClass (push π x) v) : ∑ c, place M ρ c.γ (push (Φ c) x) (f.1 c.γ) = 0 := by
  refine .trans ?_ ((hecke M S ρ).kills (d := d) (f := f) l (by rw [frobenius_q]; exact fun T e => K _ _ T f (e ▸ isForm_hops form)) (Trace.push_on (π.isMap p) o core) h)
  rw [weight_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  have a := classifies (u := []) M S c.γ (Nat.zero_le _)
  have b (y) (c : IsMax y) (t : p y) : (frobenius 𝔊).Over [] S.word (π y) := by
    simp only [Frob.Over, List.length_nil, zero_add]
    exact ((congrArg _ (core y c t)).trans ((frobenius 𝔊).act_chamber (w := S.word) _ 0)).symm
  refine .trans (by simp) (((a.comp (π.isMap p) b).same ρ (g' := c.γ) (c' := tail [] S ∘ π) ⟨m c, fun _ => a.near _, by simpa [tail] using! lies c⟩ 1 (by simp) o (f.1 c.γ)).trans ?_)
  exact congr(place M ρ c.γ $(a.1.push_comp (π.isMap p) (Trace.maps (π.isMap p) b) o) _)

end ArthurParameters.Bound
