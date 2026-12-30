import Gln.GaussianModel.ArthurParameters.TraceBound.Eigenforms
import Gln.GaussianModel.ArthurParameters.Ramified.CarrierClass
import Gln.GaussianModel.ArthurParameters.Ramified.HigherOrderCones
import Gln.GaussianModel.ArthurParameters.Ramified.ShortCycles
import Gln.GaussianModel.ArthurParameters.Ramified.CouplingProduct

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Ramified
open Cartan Word Chevalley Ground RamanujanBound Chow Trace _root_.ArthurParameters.Carrier _root_.ArthurParameters.Bound
open Satake (Mat correspondenceCycle dual moment)
variable {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} {𝔊 : Ground} {H : Type} [AddCommGroup H] [Module ℂ H]
  {u w D : List C.Node}

def Expands (q : ℕ) (x : Mat u u) (c : List C.Node →₀ ℤ) : Prop :=
  ∀ t, Satake.IsCyclic (M := ℂ) q t → t u 0 x = √q ^ u.length * c.sum fun w m => m * ((√q : ℂ)⁻¹ ^ w.length * t w 0 1)

theorem finsum_character_smul_eq_comb {x A : Mat u u} (f : Chamber G (base 𝔊) → H) (γ : G.points 𝔊.F.K) {r} {c : ℂ} (prim : Satake.IsPrimitive x)
    (char : Expands 𝔊.q (dual x) r) (hom : Satake.IsHom (Satake.H u) (Satake.H u) 0 A) (e : x * A * x = c • x) :
    ∑ᶠ v : Chamber G (base 𝔊), Satake.ch 𝔊.q (G.pos (base 𝔊) (γ.1⁻¹ * v.out.1))⁻¹ _ 0 (dual x * dual A) • f v =
      (c * √𝔊.q ^ u.length) • comb (fun s => (√𝔊.q : ℂ)⁻¹ • hop s) (rev r) f γ := by
  choose κ val sum using exists_galleryCount H γ
  have X := prim.dual.hom
  have B : Satake.IsHom _ _ 0 (dual x * dual A) := X.mul hom.dual
  have e : dual x * dual A * dual x = c • dual x + 0 := by
    rw [Matrix.mul_assoc, ← Satake.dual_mul prim.hom.keeps hom.keeps, ← Satake.dual_mul (prim.hom.keeps.mul hom.keeps) prim.hom.keeps, e, Satake.dual_smul, add_zero]
  have key (v : Chamber G (base 𝔊)) : Satake.ch 𝔊.q (G.pos (base 𝔊) (γ.1⁻¹ * v.out.1))⁻¹ _ 0 (dual x * dual A) =
      ((c * √𝔊.q ^ u.length) • Finsupp.linearCombination ℤ (fun u => (√𝔊.q : ℂ)⁻¹ ^ u.length • κ u) r) v := by
    have t := Satake.isCyclic_character (q := 𝔊.q) Nat.card_pos.ne' (G.pos (base 𝔊) (γ.1⁻¹ * v.out.1))⁻¹
    have := t.cyclic X B
    rw [← Matrix.mul_assoc, prim.dual.idem, e, add_zero (0 : ℤ), t.linear c X .zero, char _ t] at this
    rw [this, t.zero]
    simp [val, galleryCount, Finsupp.sum, Finsupp.linearCombination_apply, mul_assoc, mul_left_comm]
  simp only [key]
  refine (finsum_eq_sum_of_support_subset _ fun _ h => Finsupp.mem_support_iff.2 (left_ne_zero_of_smul h)).trans ((map_smul (Finsupp.linearCombination ℂ f) ..).trans (congrArg _ ?_))
  have (u : List C.Node) : (u.map fun s => (√𝔊.q : ℂ)⁻¹ • hop s).prod f = (√𝔊.q : ℂ)⁻¹ ^ u.length • (u.map (hop ·)).prod f := by
    induction u <;> simp [*, pow_succ', mul_smul, -inv_pow]
  exact r.induction_linear (by simp) (by simp +contextual) fun _ m => by simp [sum, this, -List.map_reverse, smul_comm m]

theorem kills {𝔖 : Setup G 𝔊 w} {E : Embedding 𝔖} {M : E.Moduli} {S : Side G 𝔊 w} {ρ : Representation ℂ 𝔖.Γ H} {N d} {v : Satake.Sub S.word → Satake.Frac ι}
    (l : N ≤ 𝔖.radius / 4) {f : equivariant (base 𝔊) (inclusion 𝔖) ρ}
    (K : ∀ T : Satake.Trace _ ℂ 𝔊.q N S.word, T.B = (hops · (inclusion 𝔖) ρ) → T.tr [] d (.of fun y _ => v y.2) f = 0)
    {Y : Variety 𝔊.k} [Y.Projective] {p : Y.Point → Prop} (π : Mor Y (G.B S.word 𝔊.k)) (core : ∀ y, IsMax y → p y → ch S.word.length (π y) = ch 0 (π y))
    {Φ : 𝔖.Site → Y.Point → M.X.Point} (m : ∀ c, IsMap (hull p) (Φ c))
    (lies : ∀ c y, IsMax y → p y → ∃ z, Φ c y = (M.germ z).pt ∧ Lies S (fun j => 𝔊.const 𝔊.k c.γ.1 • mix j (π y)) z) {x} (o : x ∈ OnHull p)
    (h : HasClass (push π x) v) : ∑ c, Bound.place M ρ c.γ (push (Φ c) x) (f.1 c.γ) = 0 := by
  refine .trans ?_ ((Bound.hecke M S ρ).kills (d := d) (f := f) l (by rwa [frobenius_q]) (Trace.push_on (π.isMap p) o core) h)
  rw [weight_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  have a := classifies (u := []) M S c.γ (Nat.zero_le _)
  have b (y) (c : IsMax y) (t : p y) : (Bound.frobenius 𝔊).Over [] S.word (π y) := by
    simp only [Frob.Over, List.length_nil, zero_add]
    exact ((congrArg _ (core y c t)).trans ((Bound.frobenius 𝔊).act_chamber (w := S.word) _ 0)).symm
  refine .trans (by simp) (((a.comp (π.isMap p) b).same ρ (g' := c.γ) (c' := tail [] S ∘ π) ⟨m c, fun _ => a.near _, by simpa [tail] using! lies c⟩ 1 (by simp) o (f.1 c.γ)).trans ?_)
  exact congr(Bound.place M ρ c.γ $(a.1.push_comp (π.isMap p) (Trace.maps (π.isMap p) b) o) _)

theorem chern_pow {𝔖 : Setup G 𝔊 w} [𝔖.Wide] {E : Embedding 𝔖} {M : E.Moduli} {S : Side G 𝔊 w} {ρ : Representation ℂ 𝔖.Γ H} {t N d j x g L} {v : Satake.Sub S.word → Satake.Frac ι}
    (l : N ≤ 𝔖.radius / 4) {f : equivariant (base 𝔊) (inclusion 𝔖) ρ}
    (K : ∀ T : Satake.Trace _ ℂ 𝔊.q N S.word, T.B = (hops · (inclusion 𝔖) ρ) → T.tr [] d (.of fun y _ => bundle y.2 g ^ j * v y.2) f = 0) {a : ℕ} (pos : 0 < a)
    (e : ∀ x ∈ on (S.F.cone.B.zeros S.F.cone.core), Variety.Test.chern L (cycle M S ρ t (f.1 ·.γ) x) = cycle M S ρ t (f.1 ·.γ) (chern (Y := S.F.cone.B) (a • S.F.map.deg g) x))
    (o : x ∈ on (S.F.cone.B.zeros S.F.cone.core)) (h : HasClass (push (Y := S.F.cone.B) S.F.map.pt x) v) :
    (Variety.Test.chern L ^ j : Module.End ℂ _) (cycle M S ρ t (f.1 ·.γ) x) = 0 := by
  let π : Mor S.F.cone.B (G.B S.word 𝔊.k) := @Mor.of _ _ _ _ S.F.cone.B _ _ S.F.map (inferInstanceAs S.F.map.Linear)
  have up : IsUpperSet (S.F.cone.B.zeros S.F.cone.core) := fun _ _ l m => Variety.mem_zeros_of_le m l
  obtain ⟨y, o, h, e⟩ : ∃ y ∈ on (S.F.cone.B.zeros S.F.cone.core), HasClass (push π y) (fun ε => bundle ε g ^ j * v ε) ∧
      (Variety.Test.chern L ^ j : Module.End ℂ _) (cycle M S ρ t (f.1 ·.γ) x) = (a : ℂ) ^ j • cycle M S ρ t (f.1 ·.γ) y := by
    clear K
    induction j with
    | zero => exact ⟨x, o, by simpa using! h, by simp⟩
    | succ j ih =>
      obtain ⟨y, o, h, q⟩ := ih
      refine ⟨(a : ℂ)⁻¹ • chern (a • π.deg g) y, Submodule.smul_mem _ _ (Finsupp.supported_mono Set.inter_subset_left
        ((isMap_id up).gysin_on (Set.mapsTo_univ ..) o)), (Localises.mul (g := g) h fun P => ?_).congr fun _ => by congr! 2; ring!, ?_⟩
      · rw [π.degree_push, π.degree_push, map_smul, LinearMap.smul_apply, degree_chern, map_nsmul, smul_mul_assoc, map_nsmul, map_mul (Chow.Sym.map _), Sym.map_c₁]
        simp [pos.ne']
      rw [pow_succ', Module.End.mul_apply, q, map_smul, e y o, map_smul, pow_succ, mul_smul, smul_inv_smul₀ (mod_cast pos.ne')]; rfl
  have point (y) (c : IsMax y) (m : y ∈ S.F.cone.B.zeros S.F.cone.core) : ∃ m : Gal 𝔊.k, (S.F.model.coords m).pt = y ∧ π y = Trace.pt G _ (S.F.gal m) ∧
      G.last S.word (S.F.gal m) ∈ G.I (loop _) := by
    obtain ⟨v, rfl⟩ := Variety.Point.exists_coords c
    obtain ⟨l, rfl⟩ := S.F.model.coords_surjective v
    exact ⟨l, rfl, S.F.map_pt l, S.F.mem_core.1 m⟩
  rw [e]
  refine smul_eq_zero_of_right _ (.trans (by simp [Bound.cycle]) (kills (M := M) (v := fun ε => bundle ε g ^ j * v ε) l K (p := (· ∈ S.F.cone.B.zeros S.F.cone.core)) π (fun y c m => ?_)
    (fun c => (isMap_chart (M.chart S c.γ t)).mono (upper_hull _) fun y m => by_contra fun no => ?_) (fun γ y c m => ?_) (fun y m _ l _ => up l (o m)) h))
  · obtain ⟨m, -, e, h⟩ := point y c m
    rw [e, chamber_point le_rfl]; exact QuotientGroup.eq.2 (by simpa)
  · obtain ⟨z, l, c, no⟩ := Variety.Point.exists_isMax_mem (Variety.isClosed_zeros _).isOpen_compl no
    exact no (m z l c)
  obtain ⟨m, rfl, e, h⟩ := point y c m
  exact ⟨_, M.chart_pt t ((S.point h).lies 𝔖 γ.γ), e ▸ lies_of_lies ((S.point h).lies 𝔖 γ.γ)⟩

variable {𝔖 : Setup G 𝔊 (D ++ D.reverse)} [𝔖.Wide] {E : Embedding 𝔖} {M : E.Moduli} {ξ : (ι → ℤ) × ℤ →+ ℤ} {h : G.Contracts ξ} {A : M.Atlas (sides 𝔊 D h)} {b : n} {r : ℕ}

set_option maxHeartbeats 1600000 in
theorem exists_eigenform [Nonempty ι] (B : TrivializedClassPair A b r) {l} (ample : Satake.IsAmple l) (hl : ∀ i ε, bundle ε (heavy (sides 𝔊 D h i).F b r) = l (Satake.walk (half D i) ε.1))
    {x : ∀ i, Mat (half D i) (half D i)} (prim : ∀ i, Satake.IsPrimitive (x i)) (opp : ∀ i w, correspondenceCycle (x !i) w = correspondenceCycle (dual (x i)) w) {j} (high : 2 * longest C ≤ j)
    (order : ∀ i, ∃ N ≤ j, ∃ c > (0 : ℝ), (∀ j < N, Satake.HasValue (Limit.spec (sides 𝔊 D h i).F) (moment l (x i) j) 0) ∧
      Satake.HasValue (Limit.spec (sides 𝔊 D h i).F) (moment l (x i) N) ((-1) ^ N * c))
    (pr : ∀ i, ∃ N ≤ 𝔊.p ^ (𝔊.F₀.f - 1), Limit.Precise (sides 𝔊 D h i).F N) {c : Bool → _} (char : ∀ i, Expands 𝔊.q (dual (x i)) (c i)) {d} (roomy : d + 1 ≤ 𝔖.radius / 4) :
    ∃ m : ∀ i, (cone (sides 𝔊 D h i).F b r).EigenvectorSplitting, (∀ i, ∑ d ∈ (m i).weights, |(m i).mass d| ≤ Fintype.card (Satake.Sub (half D i)) ^ 2) ∧
      (∀ i, (m i).Positive j) ∧ (m false).profile ((sides 𝔊 D h false).F.detector (D := D) rfl).z ≠ 0 ∧
      ∀ {H : Type} [AddCommGroup H] [Module ℂ H] {ρ : Representation ℂ 𝔖.Γ H} (f : Bool → equivariant (base 𝔊) (inclusion 𝔖) ρ) (z : Bool → ℂ),
        (∀ v, (f false).1 v ≠ 0) → (∀ i, f i ∈ short (hops · (inclusion 𝔖) ρ) d) → (∀ i, comb (fun s => (√𝔊.q : ℂ)⁻¹ • hop s) (rev (c i)) (f !i).1 = z i • (f i).1) →
        ∃ F : B.carrier.Eigenform m ρ D.length j, F.b false * F.b true = z false * z true := by
  have : M.cover.Smooth := ⟨M.cover_I ▸ M.smooth⟩
  have len (i) : (half D i).length = D.length := by cases i <;> simp [half]
  choose N le a pos low top using order
  choose m mass positive cyc profile using fun i => exists_eigenvectorSplitting (sides 𝔊 D h i).F b r rfl (prim i) (hl i) (pos i) (low i) (top i)
  choose y o dim cls gen using cyc
  refine ⟨m, mass, fun i => (positive i).imp fun _ => .imp_left (·.trans (le i)), fun zero => ?_, fun {H _ _ ρ} f z no near eigen => ?_⟩
  · obtain ⟨a, na, p⟩ := Limit.exists_isProbe_detector_smul_one (D := D) (sides 𝔊 D h false).F rfl
    have e : x false = 0 := by simpa [zero, (prim _).idem, na] using profile false _ (a • (1 : Mat (half D false) _)) p
    simpa [(pos false).ne'] using (top false).unique (c := 0) (by simpa [e, moment] using .zero)
  refine ⟨⟨fun i (c : 𝔖.Site) => (f i).1 c.γ, fun e => (𝔖.exists_site (one_mem _)).elim fun _ p => p.2.elim fun c _ => no _ (congrFun e c),
    fun i => cycle M (sides 𝔊 D h i) ρ (A.t i) ((f i).1 ·.γ) (y i), fun i => ?_, fun i => ?_, fun i u v e => ?_,
    fun i => √𝔊.q ^ D.length * z i / (sides 𝔊 D h !i).F.q ^ D.length, fun {i} (c : 𝔖.Site) v mem => ?_⟩, ?_⟩
  · refine (Bound.cycle_apply ..).trans (Finset.sum_congr rfl fun d _ => (DFunLike.congr_fun (test_ringChar (M := M) (ρ := ρ) _) _).trans <| .trans ((Limit.transports A.carrier (i := i) d).gen ρ
      (a := (m i).x.mapDomain fun a : _ × ℤ => (sides 𝔊 D h i).F.cone.point a.1) (core_dom M _ ρ _ d.γ ((f i).1 d.γ)) (Limit.mem_rat_core _) (fun _ h => ?_) (o i) (.trans ?_ (gen i))).symm ?_)
    · classical
      obtain ⟨a, mem, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support h)
      exact Ideal.span_le.2 (Set.range_subset_iff.2 ((m i).x_le a mem))
    all_goals exact Finsupp.sum_mapDomain_index (fun _ => zero_smul ..) fun _ _ _ => add_smul ..
  · rw [Bound.cycle_apply, ← (y i).sum_single]
    simp only [map_finsuppSum]
    refine Submodule.sum_mem _ fun d _ => Submodule.sum_mem _ fun v mem => ?_
    obtain ⟨r, iff, e⟩ := (isMap_chart (M.chart (sides 𝔊 D h i) d.γ (A.t i))).push_single (o i mem)
    obtain rfl | ne := eq_or_ne r 0 <;> simp only [e, test, Finsupp.linearCombination_single]
    · simp
    exact Submodule.smul_mem _ _ (M.cover.cyc_mem_below (by rw [iff.1 ne, dim i v mem, len]; omega) _)
  · have step {L g} (e : ∀ c, (B.φ i c).deg L = g) {x} (o : x ∈ on ((sides 𝔊 D h i).F.cone.B.zeros (sides 𝔊 D h i).F.cone.core)) (f) :
        Variety.Test.chern L (cycle M (sides 𝔊 D h i) ρ (A.t i) f x) = cycle M _ ρ (A.t i) f (chern g x) := by
      rw [Bound.cycle_apply, Bound.cycle_apply, map_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      have dom := core_dom M (sides 𝔊 D h i) ρ (A.t i) c.γ (f c)
      rw [← e c, ← test_chern ((isMap_chart _).push_on (fun y m => dom ⟨y, m, rfl⟩) o)]
      exact (test_rat ((push_chart_chern (withPt (B.same i c)) L o).mono (rat_mono dom))).symm
    have zero {u} : (Variety.Test.chern (B.L i) ^ (u + 1) : Module.End ℂ _) (cycle M (sides 𝔊 D h i) ρ (A.t i) ((f i).1 ·.γ) (y i)) = 0 := by
      rw [pow_succ, Module.End.mul_apply, step (B.near i) (o i), ← step (L := 0) (fun _ => map_zero _) (o i)]; simp
    have far := chern_pow (M := M) (j := j + 1) (f := f i) (d := (j + 1 : ℕ) + ((half D i).length + 0)) (v := correspondenceCycle (x i) _) (g := heavy (sides 𝔊 D h i).F b r) roomy (fun T e => by
      simp only [hl]
      exact of_short _ ⊥ (e ▸ near i : f i ∈ short T.B d) fun u f l z =>
        tr_short T 𝔊.F₀.one_lt_q ample rfl (map_homs.le ⟨_, (prim i).hom, rfl⟩) (Nat.lt_succ_of_le l) (Nat.lt_succ_of_le high) z)
      (B.a_pos i) (fun _ o => step (fun c => (B.far i c).trans (congrArg _ (smul_coneClass_eq_map_deg ..))) o _) (o i) (cls i)
    change (Variety.Test.chern (B.L false) ^ u * Variety.Test.chern (B.L true) ^ v : Module.End ℂ (M.cover.Test ρ)) _ = 0
    cases i
    · obtain _ | u := u
      · rwa [pow_zero, one_mul, show v = j + 1 by omega]
      rw [(Commute.pow_pow (a := Variety.Test.chern (B.L false)) (b := Variety.Test.chern (B.L true)) (LinearMap.ext (Variety.Test.chern_comm _ _)) ..).eq,
        Module.End.mul_apply, zero, map_zero]
    obtain _ | v := v
    · rwa [pow_zero, mul_one, show u = j + 1 by omega]
    rw [Module.End.mul_apply, zero, map_zero]
  · obtain ⟨P, p⟩ := Limit.exists_hasClassOfMorphism (D := half D i) (sides 𝔊 D h i).F rfl mem
    refine (against_cycle A (pr i).choose_spec.2 (pr i).choose_spec.1 c p (prim i).dual.hom (o !i) (by simpa only [len] using dim !i) (opp i _ ▸ cls !i) (f !i)
      (fun _ => rfl) (fun _ => walk_of_character_ne_zero) rfl).trans ?_
    rw [finsum_character_smul_eq_comb _ _ (prim i) (char i) p.hom (profile i v P p), eigen, Pi.smul_apply, map_smul, map_smul, smul_smul, smul_smul, len]
    exact congrArg₂ _ (by ring) rfl
  change _ / (𝔊.q : ℂ) ^ _ * (_ / ((1 : ℕ) : ℂ) ^ _) = _
  have : (√𝔊.q : ℂ) ≠ 0 := by simp [q_pos.ne']
  rw [Nat.cast_one, one_pow, show (𝔊.q : ℂ) = √𝔊.q * √𝔊.q from mod_cast (Real.mul_self_sqrt (by simp)).symm, mul_pow]; field

end ArthurParameters.Ramified
