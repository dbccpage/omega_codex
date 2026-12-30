import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.AmbientLimit

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Diagonal

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Seeds PartialClassEmbedding PartialClassEmbedding.Test
open Tests.Limit (Lim)
open scoped ENNReal NNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _
local notation "I" => ℕ × ℕ × ℕ

theorem eventually_big {J ι : Type} {R : J → Type} [∀ i, Ring (R i)] [∀ i, BigLength (R i)] {U c} {p : ι → Lim R U c → Prop} (h : ∀ i, ∀ᶠ L in Tests.Limit.big R U c, p i L) :
    ∀ᶠ L in Tests.Limit.big R U c, ∀ i, p i L := by
  choose κ _ h using fun i => (atTop_basis.comap _).eventually_iff.1 (h i)
  exact (atTop_basis.comap _).eventually_iff.2 ⟨iSup κ, trivial, fun _ l i => h i ((le_ciSup Cardinal.bddAbove_of_small i).trans l)⟩

theorem exists_descends {B F R V : Type} [Ring B] [Ring F] [Ring R] [AddCommGroup V] [Module R V] {p : B →+* F} (onto : Function.Surjective p) (ρ : B →+* Module.End R V)
    {K : Submodule R V} (keeps : ∀ s, K ≤ K.comap (ρ s)) (null : ∀ s, p s = 0 → ∀ v, K.mkQ (ρ s v) = 0) : ∃ w : F →+* Module.End R (V ⧸ K), ∀ s, w (p s) ∘ₗ K.mkQ = K.mkQ ∘ₗ ρ s :=
  ⟨p.liftOfSurjective onto ⟨.mk' ⟨⟨fun s => K.mapQ K _ (keeps s), by ext; simp⟩, fun _ _ => by ext; simp⟩ fun _ _ => by ext; simp,
    fun s z => Submodule.linearMap_qext _ (LinearMap.ext (null s z))⟩, fun s => by rw [RingHom.liftOfRightInverse_comp_apply]; rfl⟩

namespace Native
variable {P F : Type} [Divisors P] [OpField F] {d : ℕ} {X : Model P d} {H : (convex P).Convex} {A : Native X} (ρ : F →+* Module.End A.R A.N)

local notation "𝐡" => Tests.Space.polar H

def share (U : A.Sub) : ℝ≥0∞ := ⨅ s : {s // U ≤ (ρ s).range}, ‖s.1‖ₑ

theorem share_le {U s} (l : U ≤ (ρ s).range) : share ρ U ≤ ‖s‖ₑ := iInf_le_of_le ⟨s, l⟩ le_rfl

theorem share_bot : share ρ ⊥ = 0 := by simpa using share_le ρ (s := 0) bot_le

theorem share_sup (U U') : share ρ (U ⊔ U') ≤ share ρ U + share ρ U' := ENNReal.le_iInf_add_iInf fun s t => let ⟨c, a, b, l⟩ := exists_dvd_both s.1 t.1
  (share_le ρ (sup_le (s.2.trans (range_le_of_dvd _ a)) (t.2.trans (range_le_of_dvd _ b)))).trans (by grw [← ofReal_norm, l, ENNReal.ofReal_add_le, ofReal_norm, ofReal_norm])

theorem share_map (s) (U : A.Sub) : share ρ (U.map (ρ s)) ≤ share ρ U := le_iInf fun t => (share_le ρ (s := s * t.1) (by
  rw [map_mul, Module.End.mul_eq_comp, LinearMap.range_comp]; exact Submodule.map_mono t.2)).trans (enorm_le_iff_norm_le.2 (rank_mul_le_right ..))

variable (A) in
abbrev copies : Tests.Limit.Fam fun _ : I => A.R := fun _ => .of _ A.N

variable (L : Lim (fun _ : ℕ × ℕ × ℕ => A.R) tripleUltrafilter fun _ => 1⁻¹)

def nulls := (𝔤).closure (faint (V := A.copies) L fun _ => share ρ)

theorem nulls_le {g : I → Module.End A.R A.N} (h : ∀ q U, share ρ (.map (g q) U) ≤ share ρ U) : nulls ρ L ≤ (nulls ρ L).comap (onEnd L A.copies g) :=
  (Gauge.closure_mono _ (faint_le (V := A.copies) (ω := fun _ => share ρ) h)).trans (Gauge.closure_comap ..).le

theorem exists_terms : ∃ w : UltraPower (UltraPower (UltraPower F late) late) late →+* Module.End L.S (_ ⧸ nulls ρ L),
    ∀ s, w (mk₃ s) ∘ₗ (nulls ρ L).mkQ = (nulls ρ L).mkQ ∘ₗ onEnd L A.copies (ρ <| s ·) := by
  refine exists_descends mk₃_surjective ((onEnd L A.copies).comp (ρ.compLeft I)) (K := nulls ρ L) (fun s => nulls_le ρ L fun i => share_map ρ (s i)) fun s z v => ?_
  exact (Submodule.Quotient.mk_eq_zero _).2 (Gauge.le_closure _ _ ((Submodule.Quotient.mk_eq_zero _).1 (mk_onEnd (L := L) (V := A.copies) (ω := fun _ => share ρ) (g := (ρ <| s ·))
    (tendsto_nhds_bot_mono' (by simpa [z] using ENNReal.tendsto_ofReal (tendsto_mk₃ s)) fun q => share_le ρ (s := s q) le_rfl) v)))

def limit (Z : A.Sub) := (lim (V := A.copies) L fun _ => Z).map (nulls ρ L).mkQ

variable {ρ L} {w : UltraPower (UltraPower (UltraPower F late) late) late →+* Module.End L.S (_ ⧸ nulls ρ L)}
  (e : ∀ s, w (mk₃ s) ∘ₗ (nulls ρ L).mkQ = (nulls ρ L).mkQ ∘ₗ onEnd L A.copies (ρ <| s ·)) (sees : Sees L A.copies)

include e in
theorem exists_lift {π : Module.End A.R A.N} (comm : ∀ s, Commute π (ρ s)) : ∃ f, (∀ s, Commute f (w s)) ∧ ∀ Z, (limit ρ L Z).map f = limit ρ L (Z.map π) := by
  have k := nulls_le ρ L (g := fun _ => π) fun _ U => le_iInf fun t => share_le ρ (Submodule.map_le_iff_le_comap.2 fun _ m =>
    let ⟨v, e⟩ := t.2 m; ⟨π v, e ▸ LinearMap.congr_fun (comm t).eq.symm v⟩)
  refine ⟨Submodule.mapQ _ _ _ k, mk₃_surjective.forall.2 fun s => Submodule.linearMap_qext _ ?_,
    fun Z => by rw [limit, ← Submodule.map_comp, Submodule.mapQ_mkQ, Submodule.map_comp, map_onEnd, limit]⟩
  simp only [Module.End.mul_eq_comp, LinearMap.comp_assoc, e, Submodule.mapQ_mkQ]; simp only [← LinearMap.comp_assoc, e, Submodule.mapQ_mkQ]
  exact congrArg (nulls ρ L).mkQ.comp (Commute.map (x := fun _ => π) (y := (ρ <| s ·)) (funext fun q => comm (s q)) (onEnd L A.copies))

include sees

theorem gauge_copies {Z Z' : A.Sub} (fin : 𝔤 Z Z' ≠ ∞) : 𝔤 (lim (V := A.copies) L fun _ => Z) (lim L fun _ => Z') = 𝔤 Z Z' := by
  have t := sees.tendsto (Z := fun _ => Z) (Z' := fun _ => Z') (x := (𝔤 Z Z').toNNReal)
  have one (x : ℝ≥0∞) : (1⁻¹ : ℝ≥0) * x = x := by simp
  simp only [one, ENNReal.coe_toNNReal fin] at t
  exact tendsto_nhds_unique (t (.of_forall fun _ => le_rfl)) tendsto_const_nhds

set_option maxHeartbeats 800000 in
theorem gauge_nulls (K : Type) [OpField K] [Consts K F] [Serves K F] {Γ : A.Sub} (full : ∀ c, Γ ≤ Γ.comap (ρ (emb K F c)))
    (fin : 𝔤 Γ ⊥ ≠ ∞) : 𝔤 (lim (V := A.copies) L (fun _ => Γ) ⊓ (nulls ρ L).mkQ.ker) ⊥ = 0 := by
  rw [Submodule.ker_mkQ, ← le_zero_iff]
  refine (Gauge.mono_left _ ((inf_le_inf_right _ (Gauge.le_closure 𝔤 _)).trans (Gauge.closure_inf ..).ge)).trans ((Gauge.closure_left ..).trans_le ?_)
  refine ENNReal.le_of_forall_pos_le_add fun ε p _ => Gauge.le_of_fg _ fun U l f => ?_
  obtain ⟨Z, t, k⟩ := exists_faint (V := A.copies) (ω := fun _ => share ρ) (fun _ => share_bot ρ) (fun _ => share_sup ρ) f (l.trans inf_le_right)
  rw [zero_add]
  refine (Gauge.mono_left _ ((le_inf (l.trans inf_le_left) k).trans (lim_inf L _ Z).ge)).trans <| sees.le_bot ((t.eventually_lt_const (ENNReal.div_pos (ENNReal.coe_pos.2 p).ne' fin)).mono fun i l => ?_)
  rw [share, iInf_lt_iff] at l
  obtain ⟨⟨s, into⟩, l⟩ := l
  rw [inv_one, ENNReal.coe_one, one_mul]
  exact (Gauge.mono_left _ (inf_le_inf_left _ into)).trans ((gauge_share K _ ρ full fin s).trans (ENNReal.mul_le_of_le_div l.le))

theorem le_limit {Z Γ} (null : 𝔤 (lim (V := A.copies) L (fun _ => Γ) ⊓ (nulls ρ L).mkQ.ker) ⊥ = 0) (fin : 𝔤 Γ ⊥ ≠ ∞) (l : Z ≤ Γ) : 𝔤 Z ⊥ ≤ 𝔤 (limit ρ L Z) ⊥ := by
  rw [← gauge_copies sees (ne_top_of_le_ne_top fin (Gauge.mono_left _ l)), lim_bot (V := A.copies), ← Gauge.map_add_ker _ (nulls ρ L).mkQ (lim L _),
    le_zero_iff.1 ((Gauge.mono_left _ (inf_le_inf_right _ (lim_mono (V := A.copies) L fun _ => l))).trans null.le), add_zero, limit]

variable [NeZero d]

omit sees in
theorem Lattice.eventually_has {T : Test (X.self.all.axes H)} {Z} (k : A.Lattice Z) (p : T.IsPlain) (b) : ∀ᶠ L in Tests.Limit.big (fun _ : I => A.R) tripleUltrafilter fun _ => 1⁻¹,
    ∀ η a, T.Has (A.action H).hom (next d b) Z η a → T.Has (limAct (V := A.copies) L fun _ => (A.action H).hom) b (fun g => lim L fun _ => Z g) (next d b * η) a :=
  (PartialClassEmbedding.eventually_has (V := A.copies) (b := b) (m := ∑ n ∈ .Iic (next d b), (𝔤 (Z (n • 𝐡)) ⊥).toNNReal) (fun _ => p.acts (A.action H)) (fun _ => k.keeps) (by simp) fun n l _ => by
    rw [inv_one, ENNReal.coe_one, one_mul, ← ENNReal.coe_toNNReal (k.finite _), ENNReal.coe_le_coe]
    exact Finset.single_le_sum_of_canonicallyOrdered (f := fun n : ℕ => (𝔤 (Z (n • 𝐡)) ⊥).toNNReal) (Finset.mem_Iic.2 l)).mono
      fun L h η a t => (h η a).1 (.of_forall fun _ => by simpa using t)

variable (A L) in
def PreservesLatticeTests : Prop := ∀ (H : (convex P).Convex) (T : Test (X.self.all.axes H)) (b) (Z : Deg H → _), T.IsPlain ∧ A.Lattice Z →
  ∀ η a, T.Has (A.action H).hom (next d b) Z η a → T.Has (limAct (V := A.copies) L fun _ => (A.action H).hom) b (fun g => lim L fun _ => Z g) (next d b * η) a

omit sees in
variable (A) in
theorem eventually_keeps : ∀ᶠ L in Tests.Limit.big (fun _ : I => A.R) tripleUltrafilter fun _ => 1⁻¹, Sees L A.copies ∧ A.PreservesLatticeTests L :=
  ((eventually_sees fun _ : Unit => A.copies).mono fun _ h => h ()).and <| eventually_big fun _ => eventually_big fun _ => eventually_big fun b => eventually_big fun _ =>
    eventually_imp_distrib_left.2 fun k => k.2.eventually_has k.1 b

include e in
set_option maxHeartbeats 400000 in
theorem PreservesLatticeTests.tends (has : A.PreservesLatticeTests L) {j : X.self.Fn → F} (same : ∀ s, ρ (j s) = A.y s) {u : X.self.flat.Fn →+* _} (terms : ∀ s, u (mk₃ s) = w (mk₃ (j <| s ·))) :
    A.Tends u (limit ρ L) := by
  replace e (s) : u (mk₃ s) ∘ₗ (nulls ρ L).mkQ = (nulls ρ L).mkQ ∘ₗ onEnd L A.copies (A.y <| s ·) := by simp only [terms, e, same]
  have image (s Z) : (limit ρ L Z).map (u (mk₃ s)) = (lim L fun q => Z.map (A.y (s q))).map (nulls ρ L).mkQ := by rw [limit, ← Submodule.map_comp, e, Submodule.map_comp, map_onEnd]
  refine ⟨fun _ _ => ?_, ?_, fun _ _ => image .., fun h => ?_, fun Z Z' => ?_, fun {H T b Z η a} p k size t => ?_⟩
  · unfold limit; rw [lim_sup, Submodule.map_sup]
  · rw [limit, lim_bot (V := A.copies), Submodule.map_bot]
  · rw [← Submodule.map_le_iff_le_comap, image]; exact Submodule.map_mono (lim_mono L fun q => Submodule.map_le_iff_le_comap.2 (h q))
  · exact (eq_or_ne (𝔤 Z Z') ∞).elim (le_top.trans ·.ge) fun fin => (Gauge.map_le ..).trans (gauge_copies sees fin).le
  refine (has H T _ Z ⟨p, k⟩ η a t).push (Keeps.lim L fun _ => k.keeps) (IsAction.commutes_lim (V := A.copies) (fun _ => A.action H) ((IsAction.of u).res (X.self.constantSectionMap H))
    fun _ s _ => (e fun _ => X.self.fn s).symm) (p.acts _) fun n _ => ?_
  have l := size (n • (X.self.all.axes H).h)
  have sum := (Gauge.map_add_ker 𝔤 (nulls ρ L).mkQ _).trans (lim_bot (V := A.copies) L ▸ gauge_copies sees (k.finite (n • (X.self.all.axes H).h)))
  exact ENNReal.le_of_add_le_add_left (k.finite _) (((add_le_add l le_rfl).trans sum.le).trans le_self_add)

omit sees in
variable (A) in
theorem exists_limit : ∃ L : A.Limit, (∀ Γ, A.Full Γ → 𝔤 Γ ⊥ ≠ ∞ → L.Keeps Γ) ∧ ∀ π, (∀ s, Commute π (A.y s)) → L.Lifts π := by
  obtain ⟨L, sees, has⟩ := A.eventually_keeps.exists
  obtain ⟨w, e⟩ := exists_terms A.y L
  exact ⟨⟨_, _, w, _, has.tends e sees (j := id) (fun _ => rfl) fun _ => rfl⟩, fun _ full fin _ => le_limit sees (gauge_nulls sees X.self.C full fin) fin, fun _ => exists_lift e⟩

end Native

end FormsAsCovers.Summit.Diagonal
