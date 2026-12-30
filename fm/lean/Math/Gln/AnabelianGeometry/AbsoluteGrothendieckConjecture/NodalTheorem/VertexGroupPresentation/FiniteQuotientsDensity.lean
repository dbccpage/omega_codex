import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.ProcyclicSubgroups

namespace AbsoluteGrothendieck.ProfiniteNodalTheorem.VertexGroupPresentation₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ inc prj)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll FreeAll InAll IsCompatiblePrimitiveRootSystem₃ NuA IsGaloisTowerRamifiedAtCusps Mal IsOpenNormalInExtension Quo MkAll IsQuotE)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
noncomputable section

theorem map_surfaceRelator₂ {G H : Type} [Group G] [Group H] (t : G →* H) {g n : ℕ} (α β : Fin g → G) (x : Fin n → G) :
    t (rel α β x) = rel (fun i => t (α i)) (fun i => t (β i)) (fun c => t (x c)) := by
  simp only [rel, map_mul, map_list_prod, List.map_ofFn, Function.comp_def, map_inv]

def rightTranslationHom₄ (X : Type) [Group X] : X →* Equiv.Perm X :=
  MonoidHom.mk' (fun x => Equiv.mulRight x⁻¹) fun x y => by ext g; simp [mul_assoc]

theorem regularEmbedding_injective (X : Type) [Group X] : Function.Injective (rightTranslationHom₄ X) := fun x y h => by
  have := congrArg (fun σ : Equiv.Perm X => σ 1) h
  simpa [rightTranslationHom₄] using this

theorem bijective_quotient_out_mul {X : Type} [Group X] (H : Subgroup X) :
    Function.Bijective fun u : (X ⧸ H) × H => u.1.out * (u.2 : X) := by
  constructor
  · rintro ⟨q, h⟩ ⟨q', h'⟩ e
    have e1 : q = q' := by
      have := congrArg (QuotientGroup.mk : X → X ⧸ H) e
      simpa only [QuotientGroup.mk_mul_of_mem _ h.2, QuotientGroup.mk_mul_of_mem _ h'.2, QuotientGroup.out_eq'] using this
    subst e1
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel e))
  · intro g
    exact ⟨((g : X ⧸ H), ⟨((g : X ⧸ H).out)⁻¹ * g, QuotientGroup.eq.1 (QuotientGroup.out_eq' _)⟩), by simp⟩

theorem exists_conj_rightTranslationHom_of_orderOf_eq {X : Type} [Group X] [Finite X] {x y : X} (h : orderOf x = orderOf y) :
    ∃ σ : Equiv.Perm X, σ * rightTranslationHom₄ X x * σ⁻¹ = rightTranslationHom₄ X y := by
  classical
  have h' : orderOf x⁻¹ = orderOf y⁻¹ := by rwa [orderOf_inv, orderOf_inv]
  have hc : Nat.card (X ⧸ Subgroup.zpowers x⁻¹) = Nat.card (X ⧸ Subgroup.zpowers y⁻¹) := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.zpowers x⁻¹)
    have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.zpowers y⁻¹)
    rw [Nat.card_zpowers] at h1 h2
    rw [h1, h'] at h2
    exact Nat.eq_of_mul_eq_mul_right (orderOf_pos _) h2
  obtain ⟨e1⟩ := Finite.card_eq.1 hc
  let e2 := zpowersEquivZPowers h'
  let Φ := Equiv.ofBijective _ (bijective_quotient_out_mul (Subgroup.zpowers x⁻¹))
  let Ψ := Equiv.ofBijective _ (bijective_quotient_out_mul (Subgroup.zpowers y⁻¹))
  let σ : Equiv.Perm X := Φ.symm.trans ((e1.prodCongr e2).trans Ψ)
  have hσ : ∀ (q : X ⧸ Subgroup.zpowers x⁻¹) (i : ℕ), σ (q.out * x⁻¹ ^ i) = (e1 q).out * y⁻¹ ^ i := fun q i => by
    have e : q.out * x⁻¹ ^ i = Φ (q, ⟨x⁻¹ ^ i, i, zpow_natCast _ i⟩) := rfl
    rw [e]
    simp only [σ, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodCongr_apply, Prod.map_apply, e2,
      zpowersEquivZPowers_apply]
    rfl
  refine ⟨σ, ?_⟩
  rw [mul_inv_eq_iff_eq_mul]
  ext g
  obtain ⟨⟨q, u, hu⟩, rfl⟩ := (bijective_quotient_out_mul (Subgroup.zpowers x⁻¹)).2 g
  obtain ⟨i, rfl⟩ := mem_powers_iff_mem_zpowers.2 hu
  show σ (q.out * x⁻¹ ^ i * x⁻¹) = σ (q.out * x⁻¹ ^ i) * y⁻¹
  rw [mul_assoc, ← pow_succ, hσ, hσ, pow_succ, mul_assoc]

theorem conj_pow_mul_eq_one_of_coprime_card {P : Type} [Group P] [Finite P] {a0 a1 c : ℕ} (h1 : a1.Coprime (Nat.card P))
    (hc : c * a1 ≡ a0 [MOD Nat.card P]) {s u v : P} (h : s * u ^ a0 * s⁻¹ * v ^ a1 = 1) :
    s * u ^ c * s⁻¹ * v = 1 := by
  have e : (s * u ^ c * s⁻¹) ^ a1 = v⁻¹ ^ a1 := by
    rw [conj_pow, ← pow_mul, (pow_eq_pow_iff_modEq.2 (hc.of_dvd (orderOf_dvd_natCard u)) : u ^ (c * a1) = u ^ a0),
      inv_pow, mul_eq_one_iff_eq_inv.1 h]
  exact mul_eq_one_iff_eq_inv.2 ((powCoprime h1.symm).injective e)

theorem exists_coprime_mul_modEq {m a0 a1 : ℕ} (hm : 0 < m) (h0 : a0.Coprime m) (h1 : a1.Coprime m) :
    ∃ c : ℕ, c.Coprime m ∧ c * a1 ≡ a0 [MOD m] := by
  have : NeZero m := ⟨hm.ne'⟩
  refine ⟨((ZMod.unitOfCoprime a0 h0 * (ZMod.unitOfCoprime a1 h1)⁻¹ : (ZMod m)ˣ) : ZMod m).val,
    ZMod.val_coe_unit_coprime _, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime a1 h1,
    ← Units.val_mul, inv_mul_cancel_right, ZMod.coe_unitOfCoprime]

section
variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] {g n : ℕ} {α β : Fin g → D} {z : Fin n → D}

theorem mem_closed_subgroup_of_generators_mem (h : Gens α β z) (H : Subgroup D) (hH : IsClosed (H : Set D)) (h1 : ∀ i, α i ∈ H) (h2 : ∀ i, β i ∈ H)
    (h3 : ∀ c, z c ∈ H) (d : D) : d ∈ H := by
  have hle : (⊤ : Subgroup D) ≤ H := by
    rw [← h.2]
    refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 ?_) hH
    rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨c, rfl⟩)
    exacts [h1 i, h2 i, h3 c]
  exact hle (Subgroup.mem_top d)

theorem hom_apply_eq_of_eq_on_surfaceGenerators {P : Type} [Group P] (h : Gens α β z) {f f' : D →* P} (hf : IsLocallyConstant f)
    (hf' : IsLocallyConstant f') (h1 : ∀ i, f (α i) = f' (α i)) (h2 : ∀ i, f (β i) = f' (β i))
    (h3 : ∀ c, f (z c) = f' (z c)) (d : D) : f d = f' d :=
  mem_closed_subgroup_of_generators_mem h (f.eqLocus f') ⟨hf.prodMk hf' {u : P × P | u.1 = u.2}ᶜ⟩ h1 h2 h3 d

theorem exists_factor_of_generators_mem_range {X P : Type} [Group X] [Group P] (h : Gens α β z) (ι : X →* P) (hι : Function.Injective ι)
    {f : D →* P} (hf : IsLocallyConstant f) (h1 : ∀ i, f (α i) ∈ ι.range) (h2 : ∀ i, f (β i) ∈ ι.range)
    (h3 : ∀ c, f (z c) ∈ ι.range) : ∃ f0 : D →* X, IsLocallyConstant f0 ∧ ∀ d, ι (f0 d) = f d := by
  have hm : ∀ d, f d ∈ ι.range := mem_closed_subgroup_of_generators_mem h (ι.range.comap f) ⟨hf (ι.range : Set P)ᶜ⟩ h1 h2 h3
  have e : ∀ d, ι ((MonoidHom.ofInjective hι).symm (f.codRestrict ι.range hm d)) = f d := fun d =>
    MonoidHom.apply_ofInjective_symm hι _
  refine ⟨(MonoidHom.ofInjective hι).symm.toMonoidHom.comp (f.codRestrict ι.range hm), ?_, e⟩
  exact IsLocallyConstant.desc _ ι ((funext e : _ = (f : D → P)) ▸ hf :
    IsLocallyConstant fun d => ι ((MonoidHom.ofInjective hι).symm (f.codRestrict ι.range hm d))) hι

theorem map_eq_pow_of_mem_procyclic_pow_card {P : Type} [Group P] [Finite P] {f : D →* P} (hf : IsLocallyConstant f) {y w : D} {a : ℕ}
    (h : y * (w ^ a)⁻¹ ∈ Cyc (w ^ Nat.card P)) : f y = f w ^ a := by
  have hle : Cyc (w ^ Nat.card P) ≤ f.ker := by
    refine Subgroup.topologicalClosure_minimal _ ?_ (hf.isClosed_fiber 1)
    rw [Subgroup.zpowers_le, MonoidHom.mem_ker, map_pow]
    exact pow_card_eq_one'
  have := hle h
  rwa [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one, map_pow] at this
end

end
end AbsoluteGrothendieck.ProfiniteNodalTheorem.VertexGroupPresentation₂
