import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.ProPSurfaceExtensions.FiniteSubgroups.RankBound

noncomputable section
namespace ProPGrothendieck.SO.D
open ProPGrothendieck.SO.V MulAction Multiplicative Subgroup Topology AbsoluteGrothendieck.SecondMomentDistributions
variable {p : ℕ} [hp : Fact p.Prime]

theorem exists_form_eq_invariant_function (sd : SubgroupCohomologyStatement) {B : Type} [Group B] [TopologicalSpace B] [MeasureValuedCocycles.Pf B] [FirstCountableTopology B] (pr : ProP p B) {F : Subgroup B} [nF : F.Normal] (o : IsOpen (F : Set B))
    (i : F.index = p) (h2 : H2 p F) (tf : ∀ z ∈ F, z ^ p = 1 → z = 1) {b : B} (nb : b ∉ F) (b1 : b ^ p = 1) (φ : B → ZMod p) (lφ : IsLocallyConstant φ)
    (iφ : ∀ g c, φ (g * c * g⁻¹) = φ c) : ∃ χ : B →* Multiplicative (ZMod p), Continuous χ ∧ ∀ c, c ^ p = 1 → b⁻¹ * c ∈ F → (χ c).toAdd = φ c := by
  classical
  have fin := d1_fin i (b := b) pr tf
  have ne : Nonempty {c // c ^ p = 1 ∧ b⁻¹ * c ∈ F} := ⟨⟨b, b1, by simp⟩⟩
  let _ : MulAction B {c // c ^ p = 1 ∧ b⁻¹ * c ∈ F} :=
    { smul := fun g c => ⟨g * c.1 * g⁻¹, by rw [conj_pow, c.2.1]; simp, QuotientGroup.eq.1 ((QuotientGroup.eq.2 c.2.2).trans (by simp [d1_cm i (g : B ⧸ F)]))⟩
      one_smul := fun c => Subtype.ext (show 1 * c.1 * 1⁻¹ = _ by simp)
      mul_smul := fun g k c => Subtype.ext (show g * k * c.1 * (g * k)⁻¹ = g * (k * c.1 * k⁻¹) * g⁻¹ by group) }
  have : ContinuousSMul B {c // c ^ p = 1 ∧ b⁻¹ * c ∈ F} := ⟨continuous_induced_rng.2 ((continuous_fst.mul (continuous_subtype_val.comp continuous_snd)).mul continuous_fst.inv)⟩
  have : CompactSpace {c // c ^ p = 1 ∧ b⁻¹ * c ∈ F} := isCompact_iff_compactSpace.1 ((isClosed_eq (continuous_pow p) continuous_const).inter ((isClosed_of_isOpen F o).preimage (continuous_const_mul _))).isCompact
  have st : ∀ c : {c // c ^ p = 1 ∧ b⁻¹ * c ∈ F}, stabilizer B c = centralizer {c.1} := fun c => Subgroup.ext fun g => Subtype.ext_iff.trans (mul_inv_eq_iff_eq_mul.trans mem_centralizer_singleton_iff.symm)
  simp only [← st] at fin
  have := F.quotient_finite_of_isOpen o
  have := Fintype.ofFinite (B ⧸ F)
  have := QuotientGroup.discreteTopology o
  let ε := mulEquivOfPrimeCardEq (G := B ⧸ F) (G' := Multiplicative (ZMod p)) i (by simp)
  have ε0 : (ε (b : B ⧸ F)).toAdd ≠ 0 := fun q => nb ((QuotientGroup.eq_one_iff b).1 (ε.map_eq_one_iff.1 q))
  have lz : IsLocallyConstant (Function.uncurry fun (g : B) (x : {c // c ^ p = 1 ∧ b⁻¹ * c ∈ F}) => φ x.1 * ((ε (g : B ⧸ F)).toAdd * (ε (b : B ⧸ F)).toAdd⁻¹)) :=
    ((IsLocallyConstant.iff_continuous _).2 (QuotientGroup.continuous_mk.comp continuous_fst)).comp₂ (lφ.comp_continuous (continuous_subtype_val.comp continuous_snd))
      fun (g : B ⧸ F) (a : ZMod p) => a * ((ε g).toAdd * (ε (b : B ⧸ F)).toAdd⁻¹)
  have cz : ∀ (g k : B) (x : {c // c ^ p = 1 ∧ b⁻¹ * c ∈ F}), φ x.1 * ((ε ((g * k : B) : B ⧸ F)).toAdd * (ε (b : B ⧸ F)).toAdd⁻¹)
      = φ x.1 * ((ε (g : B ⧸ F)).toAdd * (ε (b : B ⧸ F)).toAdd⁻¹) + φ (g⁻¹ • x).1 * ((ε (k : B ⧸ F)).toAdd * (ε (b : B ⧸ F)).toAdd⁻¹) := fun g k x => by
    rw [show φ (g⁻¹ • x).1 = φ x.1 from iφ g⁻¹ x.1, QuotientGroup.mk_mul, map_mul, toAdd_mul]
    ring
  obtain ⟨y, u, ly, cy, e⟩ := (sd p B pr _ F o nF ne (fun A _ => fin A) h2 (ZMod p) 1 (sh_one fun m => ⟨1, by simp⟩)).1 _ lz fun g k x x' => by simp only [d1, MonoidHom.one_apply, Module.End.one_apply, cz, sub_self]
  replace cy : ∀ g k q x, y (g * k) (q, x) = y g (q, x) + y k (g⁻¹ • q, g⁻¹ • x) := fun g k q x => (sub_eq_zero.1 (congrFun (congrFun (congrFun cy g) k) (q, x))).symm
  refine ⟨.mk' (fun g => ofAdd (u g)) fun g k => ?_, IsLocallyConstant.continuous (f := u) ?_, fun c c1 cb => ?_⟩
  rotate_left 2
  · obtain ⟨x, rfl⟩ : ∃ x : {c // c ^ p = 1 ∧ b⁻¹ * c ∈ F}, x.1 = c := ⟨⟨c, c1, cb⟩, rfl⟩
    have e1 := e x.1 x
    rw [norm_sum_eq_zero_of_central_order_p i (N := centralizer {x.1}) (c := x.1) (y := fun g q => y g (q, x)) (fun g a k _ q => by rw [cy, show g⁻¹ • x = x from (st _).ge (inv_mem a)])
      (mem_centralizer_singleton_iff.2 rfl) (fun q => nb (by simpa using mul_mem q (inv_mem cb))) (by rw [c1]) (fun z a => by rw [mem_centralizer_singleton_iff.1 a]) (mem_centralizer_singleton_iff.2 rfl), add_zero,
      ← show (b : B ⧸ F) = x.1 from QuotientGroup.eq.2 cb, mul_inv_cancel₀ ε0, mul_one] at e1
    exact e1.symm
  · have := cz g k ne.some
    simp only [e, finsum_eq_sum_of_fintype, cy, Finset.sum_add_distrib, show ∑ q, y k (g⁻¹ • q, g⁻¹ • ne.some) = _ from Equiv.sum_comp (toPerm g⁻¹) fun q => y k (q, g⁻¹ • ne.some)] at this
    change u _ = u g + u k
    linear_combination this
  · convert ((isLocallyConstant_of_uncurry lz).comp (· ne.some)).sub ((isLocallyConstant_of_uncurry ly).comp fun f => ∑ᶠ q, f (q, ne.some)) using 1
    exact funext fun g => eq_sub_of_add_eq (e g _).symm

section
variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (α : E →* Multiplicative ℤ_[p])
theorem form_conj_invariant_closure_zpowers (χ : α.ker →* Multiplicative (ZMod p)) (cχ : Continuous χ) {σ : E} (h : ∀ x, χ (MulAut.conjNormal σ x) = χ x) :
    ∀ τ ∈ (zpowers σ).topologicalClosure, ∀ x, χ (MulAut.conjNormal τ x) = χ x := by
  let I : Subgroup E :=
    { carrier := {g | ∀ x, χ (MulAut.conjNormal g x) = χ x}
      mul_mem' := fun {a b} ha hb x => by rw [map_mul, MulAut.mul_apply, ha, hb]
      one_mem' := fun x => by rw [map_one, MulAut.one_apply]
      inv_mem' := fun {a} ha x => by rw [← ha (MulAut.conjNormal a⁻¹ x), ← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply] }
  have cI : IsClosed (I : Set E) := by
    have : (I : Set E) = ⋂ x, {g | χ (MulAut.conjNormal g x) = χ x} := by ext g; simp [I]
    rw [this]
    exact isClosed_iInter fun x => isClosed_eq (cχ.comp (continuous_induced_rng.2 (by
      show Continuous fun g : E => g * x.1 * g⁻¹
      fun_prop))) continuous_const
  exact fun τ m => topologicalClosure_minimal _ ((zpowers_le (H := I)).2 h) cI m

theorem exists_character_extend_invariant (cα : Continuous α) (θ : Multiplicative ℤ_[p] →* E) (cθ : Continuous θ) (hθ : ∀ a, α (θ a) = a) (χ : α.ker →* Multiplicative (ZMod p)) (cχ : Continuous χ)
    (inv : ∀ a x, χ (MulAut.conjNormal (θ a) x) = χ x) : ∃ χ' : E →* Multiplicative (ZMod p), Continuous χ' ∧ ∀ e (h : e * (θ (α e))⁻¹ ∈ α.ker), χ' e = χ ⟨_, h⟩ := by
  have hr : ∀ e, e * (θ (α e))⁻¹ ∈ α.ker := fun e => by rw [MonoidHom.mem_ker, map_mul, map_inv, hθ, mul_inv_cancel]
  refine ⟨MonoidHom.mk' (fun e => χ ⟨_, hr e⟩) fun e e' => ?_, cχ.comp (Continuous.subtype_mk (continuous_id.mul (cθ.comp cα).inv) _), fun e h => rfl⟩
  have : (⟨_, hr (e * e')⟩ : α.ker) = ⟨_, hr e⟩ * MulAut.conjNormal (θ (α e)) ⟨_, hr e'⟩ := Subtype.ext (by
    simp only [Subgroup.coe_mul, MulAut.conjNormal_apply, map_mul, mul_inv_rev]
    group)
  rw [this, map_mul, inv]
end
end ProPGrothendieck.SO.D
