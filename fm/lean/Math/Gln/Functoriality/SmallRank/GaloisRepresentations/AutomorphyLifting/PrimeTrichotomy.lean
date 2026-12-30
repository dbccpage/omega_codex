import Gln.Functoriality.SmallRank.Statements.AutomorphyLifting.GaloisModel
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.Statements.AutomorphyLifting.GlobalHypotheses
import Gln.Functoriality.SmallRank.HeckeAlgebras.Congruences.InducedPrime
section

open scoped NumberField Pointwise Matrix
open IsDedekindDomain CharactersWithLocalConditions

namespace AutomorphyLiftingStatement
variable {m l : ℕ} [Fact l.Prime] {A : Type} {H H' : Subgroup G}

section
variable [CommRing A] {r r' r'' : Rep m A}
lemma Iso.refl (H : Subgroup G) (r : Rep m A) : Iso H r r := ⟨1, by simp⟩
lemma Iso.symm (h : Iso H r r') : Iso H r' r := by
  obtain ⟨X, h⟩ := h; exact ⟨X⁻¹, fun g hg => by rw [h g hg]; group⟩
lemma Iso.trans (h : Iso H r r') (h' : Iso H r' r'') : Iso H r r'' := by
  obtain ⟨X, h⟩ := h; obtain ⟨Y, h'⟩ := h'
  exact ⟨Y * X, fun g hg => by rw [h' g hg, h g hg]; group⟩
lemma Iso.mono (h : Iso H r r') (hH : H' ≤ H) : Iso H' r r' := h.imp fun _ h g hg => h g (hH hg)
lemma Iso.of_triv (h : ∀ g ∈ H, r g = 1) (h' : ∀ g ∈ H, r' g = 1) : Iso H r r' :=
  ⟨1, fun g hg => by simp [h g hg, h' g hg]⟩
lemma Iso.one (h : Iso H r r') {g : G} (hg : g ∈ H) (h1 : r g = 1) : r' g = 1 := by
  obtain ⟨X, h⟩ := h; rw [h g hg, h1]; group
lemma Iso.unram {k : Fld} {P : Ideal Zb} (h : Iso (Gal k) r r') (h1 : Unram k P r) : Unram k P r' :=
  fun g hg => h.one hg.2 (h1 g hg)
lemma Unram.mono {k k' : Fld} {P : Ideal Zb} (h : Unram k P r) (hk : k ≤ k') : Unram k' P r :=
  fun g hg => h g ⟨hg.1, Gal_anti hk hg.2⟩
lemma Iso.map {B : Type} [CommRing B] (f : A →+* B) (h : Iso H r r') :
    Iso H (fun g => Matrix.GeneralLinearGroup.map f (r g))
      (fun g => Matrix.GeneralLinearGroup.map f (r' g)) := by
  obtain ⟨X, h⟩ := h
  exact ⟨Matrix.GeneralLinearGroup.map f X, fun g hg => by simp only [h g hg, map_mul, map_inv]⟩
end

lemma IsHom.mono {M : Type} [Monoid M] {r : G → M} (h : IsHom H r) (hH : H' ≤ H) : IsHom H' r :=
  fun a ha b hb => h a (hH ha) b (hH hb)
lemma IsHom.one {M : Type} [Group M] {r : G → M} (h : IsHom H r) : r 1 = 1 := by
  have := h 1 H.one_mem 1 H.one_mem; simpa using this
lemma IsHom.inv {M : Type} [Group M] {r : G → M} (h : IsHom H r) {g : G} (hg : g ∈ H) :
    r g⁻¹ = (r g)⁻¹ := by
  have := h g⁻¹ (H.inv_mem hg) g hg
  rw [inv_mul_cancel, h.one] at this; exact eq_inv_of_mul_eq_one_left this.symm
lemma IsHom.pow {M : Type} [Group M] {r : G → M} (h : IsHom H r) {g : G} (hg : g ∈ H) (n : ℕ) :
    r (g ^ n) = r g ^ n := by
  induction n with
  | zero => simpa using h.one
  | succ n ih => rw [pow_succ, h _ (H.pow_mem hg n) _ hg, ih, pow_succ]
lemma IsHom.red {ρ : Rep m (Ol l)} (h : IsHom H ρ) : IsHom H (red ρ) :=
  fun a ha b hb => by simp only [AutomorphyLiftingStatement.red, h a ha b hb, map_mul]
lemma IsHom.gen {ρ : Rep m (Ol l)} (h : IsHom H ρ) : IsHom H (gen ρ) :=
  fun a ha b hb => by simp only [AutomorphyLiftingStatement.gen, h a ha b hb, map_mul]
lemma IsRep.mono {ρ : Rep m (Ol l)} (h : IsRep H ρ) (hH : H' ≤ H) : IsRep H' ρ :=
  ⟨h.1.mono hH, h.2.mono hH⟩
lemma Iso.red {ρ ρ' : Rep m (Ol l)} (h : Iso H ρ ρ') : Iso H (red ρ) (red ρ') := h.map _
lemma Iso.gen {ρ ρ' : Rep m (Ol l)} (h : Iso H ρ ρ') : Iso H (gen ρ) (gen ρ') := h.map _
lemma gen_inj {X Y : GL (Fin m) (Ol l)}
    (h : Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) X =
      Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) Y) : X = Y := by
  ext i j
  exact congrArg (fun Z : GL (Fin m) (Ql l) => Z.val i j) h
lemma Unram.red {k : Fld} {P : Ideal Zb} {ρ : Rep m (Ol l)} (h : Unram k P (gen ρ)) :
    Unram k P (red ρ) := fun g hg => by
  have : ρ g = 1 := gen_inj (by simpa [gen] using h g hg)
  simp [AutomorphyLiftingStatement.red, this]

section
variable [Field A] {r r' : Rep m A}
lemma Irr.of_im (h : Irr H r) (hH : ∀ g ∈ H, ∃ g' ∈ H', r g' = r g) : Irr H' r := fun V hV =>
  h V fun g hg v hv => by obtain ⟨g', hg', e⟩ := hH g hg; rw [← e]; exact hV g' hg' v hv
lemma Irr.mono (h : Irr H r) (hH : H ≤ H') : Irr H' r := h.of_im fun g hg => ⟨g, hH hg, rfl⟩
lemma Irr.iso (h : Irr H r) (e : Iso H r r') : Irr H r' := by
  obtain ⟨X, e⟩ := e
  intro V hV
  have hb : Function.Surjective (Matrix.mulVecLin X.val) := fun v =>
    ⟨X⁻¹.val *ᵥ v, by simp [Matrix.mulVec_mulVec]⟩
  rcases h (V.comap (Matrix.mulVecLin X.val)) (fun g hg v hv => by
    have := hV g hg _ hv
    rw [e g hg] at this
    simpa [Matrix.mulVec_mulVec, mul_assoc] using this) with h1 | h1
  · left; rw [← Submodule.map_comap_eq_of_surjective hb V, h1, Submodule.map_bot]
  · right; rw [← Submodule.map_comap_eq_of_surjective hb V, h1, Submodule.map_top,
      LinearMap.range_eq_top.2 hb]
lemma Irr.det_ne (h : Irr H r) {X : Matrix (Fin m) (Fin m) A} (hX : X ≠ 0)
    (e : ∀ g ∈ H, X * (r g).val = (r' g).val * X) : X.det ≠ 0 := by
  rcases h (LinearMap.ker (Matrix.mulVecLin X)) (fun g hg v hv => by
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
    rw [Matrix.mulVec_mulVec, e g hg, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]) with h1 | h1
  · intro h0
    obtain ⟨v, hv, hv'⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    exact hv ((Submodule.eq_bot_iff _).1 h1 v hv')
  · exact absurd (Matrix.ext_of_mulVec_single fun i => by
      have : Pi.single i 1 ∈ LinearMap.ker (Matrix.mulVecLin X) := h1 ▸ Submodule.mem_top
      rw [Matrix.zero_mulVec]; exact this) hX
lemma Irr.schur [IsAlgClosed A] (hm : 0 < m) (h : Irr H r) (X : Matrix (Fin m) (Fin m) A)
    (e : ∀ g ∈ H, X * (r g).val = (r g).val * X) : ∃ a : A, X = a • 1 := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue (Matrix.toLin' X)
  obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
  refine ⟨a, by_contra fun hne => ?_⟩
  refine h.det_ne (r' := r) (sub_ne_zero.2 hne) (fun g hg => by
    simp [sub_mul, mul_sub, e g hg]) (Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv.2, ?_⟩)
  have := hv.apply_eq_smul
  simp only [Matrix.toLin'_apply] at this
  simp [Matrix.sub_mulVec, Matrix.smul_mulVec, this]
end

lemma lattice (hm : 0 < m) {ρ ρ' : Rep m (Ol l)} (e : Iso H (gen ρ) (gen ρ')) (h : Irr H (red ρ)) :
    Iso H ρ ρ' := by
  obtain ⟨X, e⟩ := e
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨⟨i, j⟩, hij⟩ := Finite.exists_max fun p : Fin m × Fin m => Valued.v (X.val p.1 p.2)
  have h0 : X.val i j ≠ 0 := fun h0 => X.ne_zero (by
    ext a b; simpa [h0] using hij (a, b))
  let Y : Matrix (Fin m) (Fin m) (Ol l) := fun a b => ⟨X.val a b / X.val i j, by
    rw [Valuation.mem_valuationSubring_iff, map_div₀]
    exact div_le_one_of_le₀ (hij (a, b)) zero_le⟩
  have hY : Y.map (algebraMap (Ol l) (Ql l)) = (X.val i j)⁻¹ • X.val := by
    ext a b; simp [Y, div_eq_inv_mul]; rfl
  have hc : ∀ g ∈ H, Y * (ρ g).val = (ρ' g).val * Y := fun g hg => by
    apply Matrix.map_injective (f := algebraMap (Ol l) (Ql l)) Subtype.val_injective
    have h1 : (gen ρ' g).val * X.val = X.val * (gen ρ g).val := by
      rw [e g hg, ← Units.val_mul, inv_mul_cancel_right, Units.val_mul]
    simp only [Matrix.map_mul, hY, smul_mul_assoc, mul_smul_comm]
    exact congrArg _ h1.symm
  have hd : (Y.map (IsLocalRing.residue (Ol l))).det ≠ 0 := h.det_ne (r' := red ρ')
    (fun h1 => by
      have : Y i j = 1 := Subtype.ext (div_self h0)
      simpa [this] using congrFun (congrFun h1 i) j)
    fun g hg => by
      have := congrArg (fun Z => Z.map (IsLocalRing.residue (Ol l))) (hc g hg)
      simp only [Matrix.map_mul] at this; exact this
  have hu : IsUnit Y := (Matrix.isUnit_iff_isUnit_det Y).2 (by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det] at hd
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).1 hd)
  refine ⟨hu.unit, fun g hg => ?_⟩
  rw [eq_mul_inv_iff_mul_eq]; exact Units.ext (hc g hg).symm

instance : IsAlgClosed (kl l) := by
  refine IsAlgClosed.of_exists_root _ fun p hp hirr => ?_
  obtain ⟨q, hq, -, hq'⟩ := Polynomial.lifts_and_degree_eq_and_monic
    (f := IsLocalRing.residue (Ol l)) (Polynomial.mem_lifts _ |>.2
      (Polynomial.map_surjective _ IsLocalRing.residue_surjective p)) hp
  have hd : (q.map (algebraMap (Ol l) (Ql l))).degree ≠ 0 := by
    rw [hq'.degree_map, ← hq'.degree_map (IsLocalRing.residue (Ol l)), hq]
    exact (Polynomial.degree_pos_of_irreducible hirr).ne'
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ hd
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := Ol l) (K := Ql l) (x := x)
    ⟨q, hq', by simpa [Polynomial.eval_map] using hx⟩
  refine ⟨IsLocalRing.residue _ y, ?_⟩
  rw [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_at_apply,
    map_eq_zero_iff _ Subtype.val_injective] at hx
  rw [← hq, Polynomial.eval_map, Polynomial.eval₂_at_apply, hx, map_zero]

lemma exists_ker {k : Fld} (hk : FiniteDimensional ℚ k) {ρ : Rep m (Ol l)} (h : IsRep (Gal k) ρ) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Gal N, g ∈ Gal k ∧ red ρ g = 1 := by
  have hc := (h.2.continuousWithinAt (Gal k).one_mem).continuousAt
    ((isOpen_Gal k).mem_nhds (Gal k).one_mem)
  have h1 : (gen ρ 1).val = 1 := by rw [h.1.gen.one]; rfl
  have hU : {X : Matrix (Fin m) (Fin m) (Ql l) | ∀ i j, ‖X i j - (1 : Matrix _ _ (Ql l)) i j‖ < 1}
      ∈ nhds (gen ρ 1).val := by
    refine IsOpen.mem_nhds ?_ (by simp [h1])
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_lt (by fun_prop) continuous_const
  obtain ⟨N, hN, hs⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).1
    (Filter.inter_mem (hc hU) ((isOpen_Gal k).mem_nhds (Gal k).one_mem))
  refine ⟨N, hN, fun g hg => ⟨(hs hg).2, ?_⟩⟩
  ext i j
  have h2 : (ρ g).val i j - (1 : Matrix _ _ (Ol l)) i j ∈ IsLocalRing.maximalIdeal (Ol l) := by
    rw [Valuation.mem_maximalIdeal_iff]
    have := (hs hg).1 i j
    rw [← PadicAlgCl.valuation_coe] at this
    convert (show _ < (1 : NNReal) from by exact_mod_cast this) using 2
    by_cases hij : i = j <;> simp [gen, Matrix.one_apply, hij]
  have h3 := (IsLocalRing.residue_eq_zero_iff _).2 h2
  rw [map_sub, sub_eq_zero] at h3
  simpa [red, Matrix.one_apply, apply_ite] using h3

end AutomorphyLiftingStatement
end
section

open scoped NumberField Pointwise Matrix
open IsDedekindDomain CharactersWithLocalConditions

namespace AutomorphyLiftingStatement
variable {m l : ℕ} [Fact l.Prime] {A : Type} {H H' : Subgroup G} {F F' K E₀ k k' : Fld}
  {P P' : Ideal Zb}

lemma TR.sup (h : TR K) (h' : TR F) : TR (K ⊔ F) := by
  have := h.1; have := h'.1; have := h.2; have := h'.2
  refine ⟨inferInstance, ?_⟩
  have e : ∀ k : Fld, NumberField.IsTotallyReal k ↔
      k.toSubfield ≤ NumberField.maximalRealSubfield Qb := fun k =>
    NumberField.isTotallyReal_iff_le_maximalRealSubfield (E := k.toSubfield)
  rw [e, IntermediateField.sup_toSubfield]
  exact sup_le ((e _).1 h.2) ((e _).1 h'.2)
lemma TR.of_le (h : TR F') (hle : F ≤ F') : TR F := by
  have := h.1; have := h.2
  let _ := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : FiniteDimensional ℚ F :=
    Module.Finite.of_injective (IntermediateField.inclusion hle).toLinearMap
      (IntermediateField.inclusion hle).injective
  have : Algebra.IsAlgebraic F F' := by
    have : IsScalarTower ℚ F F' := IsScalarTower.of_algebraMap_eq fun _ => by simp
    exact Algebra.IsAlgebraic.tower_top (K := ℚ) F
  exact ⟨inferInstance, NumberField.IsTotallyReal.of_algebra F F'⟩
lemma ImaginaryQuadratic.fd (h : ImaginaryQuadratic E₀) : FiniteDimensional ℚ E₀ := by
  obtain ⟨d, δ, -, -, rfl⟩ := h; exact fd_adjoin δ
lemma fd_sup (h : FiniteDimensional ℚ k) (h' : FiniteDimensional ℚ k') :
    FiniteDimensional ℚ ↥(k ⊔ k') := inferInstance
lemma ImaginaryQuadratic.conj (h : ImaginaryQuadratic E₀) (g : G) {x : G} (hx : x ∈ Gal E₀) : g⁻¹ * x * g ∈ Gal E₀ := by
  obtain ⟨d, δ, -, hδ, rfl⟩ := h
  rw [mem_Gal_adjoin] at hx ⊢
  have : g δ = δ ∨ g δ = -δ := sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [← map_pow, hδ]; simp)
  simp only [AlgEquiv.mul_apply]
  have h2 : x (g δ) = g δ := by rcases this with h | h <;> simp [h, hx]
  rw [h2]; exact g.symm_apply_apply δ
lemma Gal_sup_le_left : Gal (k ⊔ k') ≤ Gal k := Gal_anti le_sup_left
lemma Gal_sup_le_right : Gal (k ⊔ k') ≤ Gal k' := Gal_anti le_sup_right
lemma mem_Gal_sup {g : G} : g ∈ Gal (k ⊔ k') ↔ g ∈ Gal k ∧ g ∈ Gal k' := by rw [Gal_sup]; rfl
lemma loc_le : loc k P ≤ Gal k := inf_le_right
lemma loc_mono (h : k ≤ k') : loc k' P ≤ loc k P := inf_le_inf_left _ (Gal_anti h)

lemma Same.refl (k : Fld) (P : Ideal Zb) : Same k P P := ⟨1, one_mem _, by simp⟩
lemma Same.symm (h : Same k P P') : Same k P' P := by
  obtain ⟨g, hg, rfl⟩ := h; exact ⟨g⁻¹, inv_mem hg, by simp⟩
lemma Same.trans {P'' : Ideal Zb} (h : Same k P P') (h' : Same k P' P'') : Same k P P'' := by
  obtain ⟨g, hg, rfl⟩ := h; obtain ⟨g', hg', rfl⟩ := h'
  exact ⟨g' * g, mul_mem hg' hg, by rw [mul_smul]⟩
lemma Same.nat (h : Same k P P') {n : ℕ} (hn : (n : Zb) ∈ P) : (n : Zb) ∈ P' := by
  obtain ⟨g, -, rfl⟩ := h
  have := Ideal.smul_mem_pointwise_smul g _ _ hn
  rwa [show g • (n : Zb) = n from map_natCast (MulSemiringAction.toRingHom G Zb g) n] at this
lemma mem_Dec_smul {g x : G} : x ∈ Dec (g • P) ↔ g⁻¹ * x * g ∈ Dec P := by
  simp only [mem_Dec, mul_smul, inv_smul_eq_iff]
lemma mem_Ine_smul {g x : G} : x ∈ Ine (g • P) ↔ g⁻¹ * x * g ∈ Ine P := by
  simp only [mem_Ine, Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_sub, mul_smul]
  exact ⟨fun h y => by simpa using h (g • y), fun h y => by simpa using h (g⁻¹ • y)⟩
lemma Same.sig {S : Finset ℕ} (h : Same F P P') (hs : IsOverSetOrRamified F S P) : IsOverSetOrRamified F S P' := by
  refine hs.imp (fun ⟨p, a, b⟩ => ⟨p, a, h.nat b⟩) fun h1 h2 => h1 fun x hx => ?_
  obtain ⟨g, hg, rfl⟩ := h
  have := h2 (mem_Ine_smul.2 (show g⁻¹ * (g * x * g⁻¹) * g ∈ Ine P by simpa [mul_assoc] using hx))
  simpa [mul_assoc] using mul_mem (mul_mem (inv_mem hg) this) hg
lemma Same.dec (hE : ImaginaryQuadratic E₀) (h : Same F P P') (hd : Dec P ≤ Gal (F ⊔ E₀)) :
    Dec P' ≤ Gal (F ⊔ E₀) := by
  obtain ⟨g, hg, rfl⟩ := h
  intro x hx
  obtain ⟨a, b⟩ := mem_Gal_sup.1 (hd (mem_Dec_smul.1 hx))
  refine mem_Gal_sup.2 ⟨?_, by simpa [mul_assoc] using hE.conj g⁻¹ b⟩
  simpa [mul_assoc] using mul_mem (mul_mem hg a) (inv_mem hg)

section
variable {B : Type} [CommRing A] [CommRing B] {t : ℕ} {θ : G → Aˣ}
lemma Tame.map (h : Tame P t θ) (f : Aˣ →* Bˣ) (hf : ∀ x : Aˣ, x ^ t = 1 → f x = 1 → x = 1) :
    Tame P t fun g => f (θ g) := by
  obtain ⟨h1, h2, ⟨g, hg, h3⟩, N, hN, h4⟩ := h
  exact ⟨fun a ha b hb => by simp [h1 a ha b hb], fun g => by rw [← map_pow, h2, map_one],
    ⟨g, hg, fun e => h3 (hf _ (h2 g) e)⟩, N, hN, fun g hg => by simp [h4 g hg]⟩
lemma Tame.zpow (h : Tame P t θ) (s : ℤˣ) : Tame P t fun g => θ g ^ (s : ℤ) :=
  h.map (zpowGroupHom (s : ℤ)) fun x _ e => by
    rcases Int.units_eq_one_or s with rfl | rfl <;> simpa using e
lemma Tame.conj (h : Tame P t θ) (g : G) : Tame (g • P) t fun x => θ (g⁻¹ * x * g) := by
  obtain ⟨h1, h2, ⟨x, hx, h3⟩, N, hN, h4⟩ := h
  obtain ⟨N', hN', hle, hn⟩ := exists_normal N
  refine ⟨fun a ha b hb => ?_, fun _ => h2 _, ⟨g * x * g⁻¹, mem_Ine_smul.2 (by simpa [mul_assoc]),
    by simpa [mul_assoc]⟩, N', hN', fun x hx => h4 _ ⟨mem_Ine_smul.1 hx.1, Gal_anti hle ?_⟩⟩
  · rw [← h1 _ (mem_Ine_smul.1 ha) _ (mem_Ine_smul.1 hb)]; group
  · simpa using hn g⁻¹ x hx.2
end
lemma Tame.pull {t : ℕ} {θ : G → ℂˣ} (h : Tame P t θ) (ι : Ql l ≃+* ℂ) : Tame P t (pull ι θ) :=
  h.map _ fun x _ e => Units.ext (by simpa using congrArg (fun y : (Ql l)ˣ => ι y) e)

lemma TypeAt.unram {ρ : Rep m (Ol l)} {q : ℕ} {θ : G → (Ql l)ˣ} (h : TypeAt k P ρ q θ) {N : Fld}
    (hN : ∀ g ∈ Ine P ⊓ Gal N, θ g = 1) : Unram (k ⊔ N) P (gen ρ) := fun g hg => by
  obtain ⟨X, h⟩ := h
  have h1 := h g ⟨hg.1, Gal_sup_le_left hg.2⟩
  rw [hN g ⟨hg.1, Gal_sup_le_right hg.2⟩] at h1
  have h2 : X * gen ρ g * X⁻¹ = 1 := Units.ext (by simpa using h1)
  calc gen ρ g = X⁻¹ * (X * gen ρ g * X⁻¹) * X := by group
    _ = 1 := by rw [h2]; group

lemma eps_ne (g : G) : eps l g ≠ 0 := by
  simp [eps]

lemma Flag.det {ρ : Rep m (Ol l)} {χ : G → (Ql l)ˣ} (h : Flag H ρ χ) {g : G} (hg : g ∈ H) :
    (gen ρ g).val.det * eps l g ^ (∑ i : Fin m, i.val) = χ g ^ m := by
  obtain ⟨-, X, h⟩ := h
  have h1 := Matrix.det_of_isUpperTriangular (h g hg).1
  rw [Units.val_mul, Units.val_mul, Matrix.det_units_conj] at h1
  simp only [← Units.val_mul, (h g hg).2] at h1
  rw [h1, Finset.prod_mul_distrib, Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum, mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ (eps_ne g))]
  simp

lemma World.Adm.mono {R : Rep m (Ol l)} (h : World.Adm F E₀ R) (hF : F ≤ F') :
    World.Adm F' E₀ R := by
  have hle : F ⊔ E₀ ≤ F' ⊔ E₀ := sup_le_sup_right hF _
  obtain ⟨h1, h2, B, h3⟩ := h
  exact ⟨h1.mono (Gal_anti hle), fun s hs h0 => (h2 s (Gal_anti hF hs) h0).imp
    fun X e g hg => e g (Gal_anti hle hg), B, fun P a b => (h3 P a b).mono hle⟩

namespace World
variable {W : World m} {π : W.Cusp}
lemma RC.pol (h : W.RC F E₀ π) : W.Pol π := .inl ⟨_, _, h⟩
lemma RC.fld (h : W.RC F E₀ π) : W.fld π = F ⊔ E₀ := h.2.2.1
lemma RC.fd (h : W.RC F E₀ π) : FiniteDimensional ℚ ↥(F ⊔ E₀) := fd_sup h.1.1 h.2.1.fd
variable (C : W.GaloisRepCompatibility) (h : W.RC F E₀ π) (ι : Ql l ≃+* ℂ)
include C h
lemma GaloisRepCompatibility.isRep : IsRep (Gal (F ⊔ E₀)) (W.r π l ι) := h.fld ▸ C.rep π h.pol l ι
lemma GaloisRepCompatibility.unramified_iff_galoisRep_unramified (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) :
    W.unr π P ↔ Unram (F ⊔ E₀) P (gen (W.r π l ι)) := h.fld ▸ C.unr_ne π h.pol l ι P hP hl
lemma GaloisRepCompatibility.ueq (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) :
    W.unr π P ↔ W.cris l (F ⊔ E₀) P (W.r π l ι) := h.fld ▸ C.unr_eq π h.pol l ι P hP hl
lemma GaloisRepCompatibility.w0 : W.w0 π ↔ ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
    W.eta l (F ⊔ E₀) P (W.r π l ι) := h.fld ▸ C.w0_iff π h.pol l ι
lemma GaloisRepCompatibility.sp (hP : P.IsMaximal) (hs : W.st π P) (hw : (l : Zb) ∈ P → W.w0 π) :
    W.sp l (F ⊔ E₀) P (W.r π l ι) := h.fld ▸ C.auxiliary_local_property π h.pol l ι P hP hs hw
lemma GaloisRepCompatibility.adm : Adm F E₀ (W.r π l ι) := by
  classical
  obtain ⟨B, hB⟩ := C.unr_ae π h.pol
  exact ⟨C.isRep h ι, C.polar _ _ _ h l ι, insert l B, fun P hP ho =>
    (C.unramified_iff_galoisRep_unramified h ι hP (ho l (by simp) Fact.out)).1 (hB P hP fun p hp => ho p (by simp [hp]))⟩
lemma GaloisRepCompatibility.good_all (hg : W.Good K F E₀ π) : W.Auto (K ⊔ F) E₀ l ι (W.r π l ι) := by
  obtain ⟨l', _, ι', π', h', e⟩ := hg
  exact ⟨π', h', h'.fld ▸ C.one_all π π' h.pol h'.pol
    (by rw [h.fld, h'.fld]; exact sup_le_sup_right le_sup_right _) l' ι' (h'.fld ▸ e) l ι⟩
end World

end AutomorphyLiftingStatement
end
section

open scoped NumberField Pointwise Matrix
open IsDedekindDomain CharactersWithLocalConditions

namespace AutomorphyLiftingStatement
variable {F F' K E₀ k k' N : Fld} {P P' : Ideal Zb}

lemma solStep_sup (hK : FiniteDimensional ℚ K) (h : SolStep F F') : SolStep (K ⊔ F) (K ⊔ F') := by
  obtain ⟨h1, h2, hn, hs⟩ := h
  let f : Gal (K ⊔ F) →* Gal F ⧸ (Gal F').subgroupOf (Gal F) :=
    (QuotientGroup.mk' _).comp (Subgroup.inclusion Gal_sup_le_right)
  have hk : (Gal (K ⊔ F')).subgroupOf (Gal (K ⊔ F)) = f.ker := by
    ext g
    simp only [f, Subgroup.mem_subgroupOf, MonoidHom.mem_ker, MonoidHom.comp_apply,
      QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, mem_Gal_sup]
    exact ⟨fun h => h.2, fun h => ⟨Gal_sup_le_left g.2, h⟩⟩
  refine ⟨sup_le_sup_left h1 _, fd_sup hK h2, hk ▸ inferInstance, ?_⟩
  have : ((Gal (K ⊔ F')).subgroupOf (Gal (K ⊔ F))).Normal := hk ▸ inferInstance
  exact Group.isSolvable_of_isSolvable_injective (f := (QuotientGroup.kerLift f).comp
    (QuotientGroup.quotientMulEquivOfEq hk).toMonoidHom)
    ((QuotientGroup.kerLift_injective f).comp (QuotientGroup.quotientMulEquivOfEq hk).injective)

lemma tower_le (h : Relation.ReflTransGen SolStep F F') : F ≤ F' := by
  induction h with
  | refl => exact le_rfl
  | tail _ b ih => exact ih.trans b.1
lemma tower_fd (hF : FiniteDimensional ℚ F) (h : Relation.ReflTransGen SolStep F F') :
    FiniteDimensional ℚ F' := by
  induction h with
  | refl => exact hF
  | tail _ b _ => exact b.2.1
lemma tower_sup (hK : FiniteDimensional ℚ K) (h : Relation.ReflTransGen SolStep F F') :
    Relation.ReflTransGen SolStep (K ⊔ F) (K ⊔ F') :=
  h.lift (K ⊔ ·) fun _ _ => solStep_sup hK

lemma Gal_bot (g : G) : g ∈ Gal ⊥ := by simp [Gal]
def IsGaloisOverRat₂ (N : Fld) : Prop := ∀ g : G, ∀ h ∈ Gal N, g * h * g⁻¹ ∈ Gal N
lemma IsGaloisOverRat₂.over (h : IsGaloisOverRat₂ N) (hk : k ≤ N) : GalOver k N := ⟨hk, fun g _ => h g⟩

lemma bot_int (a : 𝓞 (⊥ : Fld)) : ∃ n : ℤ, a = n := by
  obtain ⟨x, hx⟩ := IntermediateField.mem_bot.1 (a : (⊥ : Fld)).2
  have hi : IsIntegral ℤ x := by
    rw [← isIntegral_algebraMap_iff (B := Qb), hx]
    exact (algebraMap (𝓞 (⊥ : Fld)) Zb a).2
  obtain ⟨n, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  exact ⟨n, NumberField.RingOfIntegers.ext (Subtype.ext (by simpa using hx.symm))⟩

lemma int_mem {p : ℕ} (hp : p.Prime) (hP : P.IsMaximal) (h : (p : Zb) ∈ P) (n : ℤ) :
    (n : Zb) ∈ P ↔ (p : ℤ) ∣ n := by
  refine ⟨fun hn => by_contra fun hd => hP.ne_top ?_, fun ⟨c, e⟩ => by
    rw [e]; push_cast; exact P.mul_mem_right _ h⟩
  obtain ⟨a, b, e⟩ := ((Nat.prime_iff_prime_int.1 hp).irreducible.coprime_iff_not_dvd.2 hd).map
    (Int.castRingHom Zb)
  rw [Ideal.eq_top_iff_one, ← e]
  exact P.add_mem (P.mul_mem_left _ (by simpa using h)) (P.mul_mem_left _ hn)

lemma under_bot {p : ℕ} (hp : p.Prime) (hP : P.IsMaximal) (h : (p : Zb) ∈ P) (n : ℤ) :
    (n : 𝓞 (⊥ : Fld)) ∈ P.under (𝓞 (⊥ : Fld)) ↔ (p : ℤ) ∣ n := by
  rw [← int_mem hp hP h]; simp [Ideal.under, Ideal.mem_comap]

lemma same_bot {p : ℕ} (hp : p.Prime) (hP : P.IsMaximal) (hP' : P'.IsMaximal) (h : (p : Zb) ∈ P)
    (h' : (p : Zb) ∈ P') : ∃ g : G, P' = g • P := by
  obtain ⟨g, -, e⟩ := trans_primes ⊥ P P' (Ideal.ext fun a => by
    obtain ⟨n, rfl⟩ := bot_int a; rw [under_bot hp hP h, under_bot hp hP' h'])
  exact ⟨g, e⟩

lemma card_bot {p : ℕ} (hp : p.Prime) (hP : P.IsMaximal) (h : (p : Zb) ∈ P) :
    Nat.card (𝓞 (⊥ : Fld) ⧸ P.under (𝓞 (⊥ : Fld))) = p := by
  let f : ℤ →+* 𝓞 (⊥ : Fld) ⧸ P.under (𝓞 (⊥ : Fld)) := Int.castRingHom _
  have hs : Function.Surjective f := fun x => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨n, rfl⟩ := bot_int a; exact ⟨n, by simp [f]⟩
  have hk : Ideal.span {(p : ℤ)} = RingHom.ker f := Ideal.ext fun n => by
    rw [Ideal.mem_span_singleton, ← under_bot hp hP h, RingHom.mem_ker,
      ← Ideal.Quotient.eq_zero_iff_mem]; simp [f]
  rw [← Nat.card_congr (RingHom.quotientKerEquivOfSurjective hs).toEquiv, ← hk,
    Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv, Nat.card_zmod]

lemma dec_le (hN : FiniteDimensional ℚ N) (hP : P.IsMaximal) (hI : Ine P ≤ Gal N) {φ : G}
    (h : IsFrob ⊥ P φ) (hφ : φ ∈ Gal N) : Dec P ≤ Gal N := fun g hg => by
  have := nf ⊥
  obtain ⟨j, i, hi, n, hn, rfl⟩ := CharactersWithLocalConditions.cyc N bot_le h (Gal_bot g) hg
  exact mul_mem (mul_mem (pow_mem hφ j) (hI hi.1)) hn

lemma ram_bound (hN : FiniteDimensional ℚ N) : ∃ n : ℕ, ∀ p : ℕ, p.Prime → n < p → UnramIn p N := by
  obtain ⟨n, hn, h⟩ := ram_finite N
  refine ⟨n, fun p hp hlt P hP hpP => h P fun hnP => ?_⟩
  have := (int_mem hp hP hpP n).1 (by simpa using hnP)
  exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (by exact_mod_cast this)) (by omega)

lemma pick (hc : ChebDen) (hN : FiniteDimensional ℚ N) (hn : IsGaloisOverRat₂ N) (g : G) {𝓛 𝓛' : Set ℕ}
    (h : HasDirichletDensityOne 𝓛) (h' : HasDirichletDensityOne 𝓛') (n : ℕ) : ∃ p : ℕ, p.Prime ∧ p ∈ 𝓛 ∧ p ∈ 𝓛' ∧ n < p ∧
      UnramIn p N ∧ ∃ P : Ideal Zb, P.IsMaximal ∧ (p : Zb) ∈ P ∧ ∃ φ, IsFrob ⊥ P φ ∧ φ⁻¹ * g ∈ Gal N := by
  obtain ⟨n', hn'⟩ := ram_bound hN
  obtain ⟨p, a, b, c, d, e⟩ := hc N hN (hn.over bot_le) g _ _ h h' (Finset.range (max n n' + 1))
  simp only [Finset.mem_range, not_lt] at d
  exact ⟨p, a, b, c, by omega, hn' p a (by omega), e⟩

lemma dec_all (hn : IsGaloisOverRat₂ N) {p : ℕ} (hp : p.Prime) (hP : P.IsMaximal) (h : (p : Zb) ∈ P)
    (hd : Dec P ≤ Gal N) (P' : Ideal Zb) (hP' : P'.IsMaximal) (h' : (p : Zb) ∈ P') :
    Dec P' ≤ Gal N := fun x hx => by
  obtain ⟨g, rfl⟩ := same_bot hp hP hP' h h'
  simpa [mul_assoc] using hn g _ (hd (mem_Dec_smul.1 hx))

lemma pick_split (hc : ChebDen) (hN : FiniteDimensional ℚ N) {𝓛 𝓛' : Set ℕ}
    (h : HasDirichletDensityOne 𝓛) (h' : HasDirichletDensityOne 𝓛') (n : ℕ) : ∃ p : ℕ, p.Prime ∧ p ∈ 𝓛 ∧ p ∈ 𝓛' ∧ n < p ∧
      (∃ P : Ideal Zb, P.IsMaximal ∧ (p : Zb) ∈ P) ∧
      ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Dec P ≤ Gal N := by
  obtain ⟨N', hN', hle, hn⟩ := exists_normal N
  obtain ⟨p, a, b, c, d, e, P, hP, hp, φ, f, g⟩ := pick hc hN' hn 1 h h' n
  exact ⟨p, a, b, c, d, ⟨P, hP, hp⟩, fun P' hP' h' => (dec_all hn a hP hp
    (dec_le hN' hP (e P hP hp) f (by simpa using g)) P' hP' h').trans (Gal_anti hle)⟩

lemma mem_Gal_cyc {n : ℕ} {g : G} : g ∈ Gal (cyc n) ↔ ∀ z : Qb, z ^ n = 1 → g z = z := by
  refine ⟨fun h z hz => mem_Gal.1 h z (IntermediateField.subset_adjoin _ _ hz), fun h => ?_⟩
  have : cyc n ≤ IntermediateField.fixedField (Subgroup.zpowers g) := by
    rw [cyc, IntermediateField.adjoin_le_iff]
    intro z hz
    rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
    intro f hf
    exact (Subgroup.zpowers_le (H := MulAction.stabilizer G z)).2 (h z hz) hf
  exact mem_Gal.2 fun x hx => (IntermediateField.mem_fixedField_iff _ _).1 (this hx) g
    (Subgroup.mem_zpowers g)
lemma fd_cyc {n : ℕ} (hn : 0 < n) : FiniteDimensional ℚ (cyc n) := by
  classical
  have : Finite {z : Qb | z ^ n = 1} := by
    refine Set.Finite.subset (Polynomial.nthRoots n (1 : Qb)).toFinset.finite_toSet fun z hz => ?_
    simpa [Polynomial.mem_nthRoots hn] using hz
  exact IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x

lemma noZeta_large (hk : FiniteDimensional ℚ k) {l : ℕ} (hl : l.Prime)
    (h : Module.finrank ℚ k + 1 < l) : NoZeta l k := fun z hz e => by_contra fun h1 => by
  have := Fact.mk hl
  have hp : IsPrimitiveRoot (⟨z, hz⟩ : k) l := by
    rw [← orderOf_eq_prime (x := (⟨z, hz⟩ : k)) (Subtype.ext e) fun h => h1 (congrArg Subtype.val h)]
    exact IsPrimitiveRoot.orderOf _
  have := minpoly.natDegree_le (A := ℚ) (⟨z, hz⟩ : k)
  rw [← Polynomial.cyclotomic_eq_minpoly_rat hp hl.pos, Polynomial.natDegree_cyclotomic,
    Nat.totient_prime hl] at this
  omega
lemma NoZeta.disj {l : ℕ} (h : NoZeta l k) (hd : LinearlyDisjointFromGalois k k' (cyc l)) : NoZeta l k' :=
  fun z hz e => h z (mem_of_fixed fun g hg => by
    obtain ⟨a, ha, hb⟩ := hd g hg
    have := congrArg a (mem_Gal_cyc.1 hb z e)
    rw [← AlgEquiv.mul_apply, mul_inv_cancel_left, mem_Gal.1 ha z hz] at this
    exact this) e
lemma NoZeta.mono {l : ℕ} (h : NoZeta l k') (hk : k ≤ k') : NoZeta l k := fun z hz => h z (hk hz)

lemma Same.under (h : Same k P P') : P.under (𝓞 k) = P'.under (𝓞 k) := by
  obtain ⟨g, hg, rfl⟩ := h
  ext a
  simp only [Ideal.under, Ideal.mem_comap, Ideal.mem_pointwise_smul_iff_inv_smul_mem,
    smul_alg (inv_mem hg)]

lemma reps (hF : FiniteDimensional ℚ F) (A : Ideal Zb → Prop) (B : Finset ℕ)
    (hA : ∀ P, A P → P.IsMaximal ∧ ¬ Off B P) : ∃ T : Finset (Ideal Zb), (∀ P ∈ T, A P) ∧
      (∀ P ∈ T, ∀ P' ∈ T, Same F P P' → P = P') ∧ ∀ P, A P → ∃ P' ∈ T, Same F P' P := by
  classical
  have := nf F
  obtain ⟨S, hS⟩ := exists_places F (B.filter Nat.Prime) (by simp)
  let c : HeightOneSpectrum (𝓞 F) → Ideal Zb := fun v =>
    if h : ∃ P, A P ∧ P.under (𝓞 F) = v.asIdeal then h.choose else ⊥
  have hc : ∀ v, (∃ P, A P ∧ P.under (𝓞 F) = v.asIdeal) → A (c v) ∧ (c v).under (𝓞 F) = v.asIdeal :=
    fun v h => by simp only [c, dif_pos h]; exact h.choose_spec
  refine ⟨(S.filter fun v => ∃ P, A P ∧ P.under (𝓞 F) = v.asIdeal).image c, ?_, ?_, fun P hP => ?_⟩
  · simp only [Finset.mem_image, Finset.mem_filter]
    rintro _ ⟨v, hv, rfl⟩; exact (hc v hv.2).1
  · simp only [Finset.mem_image, Finset.mem_filter]
    rintro _ ⟨v, hv, rfl⟩ _ ⟨v', hv', rfl⟩ h
    rw [HeightOneSpectrum.ext (((hc v hv.2).2.symm.trans h.under).trans (hc v' hv'.2).2)]
  · obtain ⟨h1, h2⟩ := hA P hP
    simp only [Off, not_forall, not_not] at h2
    obtain ⟨p, hp, hp', hpP⟩ := h2
    have e : ∃ P', A P' ∧ P'.under (𝓞 F) = (placeUnderMaximalIdeal₃ F P).asIdeal := ⟨P, hP, rfl⟩
    have := (hA _ (hc _ e).1).1
    exact ⟨c (placeUnderMaximalIdeal₃ F P), Finset.mem_image_of_mem _ (Finset.mem_filter.2
      ⟨(hS _).2 ⟨p, by simp [hp, hp'], (nat_mem_under F P p).2 hpP⟩, e⟩),
      trans_primes F _ _ (hc _ e).2⟩

end AutomorphyLiftingStatement
end
section

open scoped NumberField Pointwise Matrix
open IsDedekindDomain CharactersWithLocalConditions

namespace AutomorphyLiftingStatement
namespace World
variable {m l : ℕ} [Fact l.Prime] {W : World m} {Q : ℕ → ℕ} {π π' : W.Cusp}
  {F F' K E₀ : Fld} {ι : Ql l ≃+* ℂ}

lemma Auto.iso {R R' : Rep m (Ol l)} (h : W.Auto F E₀ l ι R)
    (e : Iso (Gal (F ⊔ E₀)) (gen R') (gen R)) : W.Auto F E₀ l ι R' :=
  h.imp fun _ h => ⟨h.1, e.trans h.2⟩

lemma auto_tower (Pr : W.AutomorphyTheorems) (hE : ImaginaryQuadratic E₀) (t : Relation.ReflTransGen SolStep F F')
    (hF' : TR F') {R : Rep m (Ol l)} (hR : Adm F E₀ R) (hi : Irr (Gal (F' ⊔ E₀)) (gen R)) :
    W.Auto F E₀ l ι R ↔ W.Auto F' E₀ l ι R := by
  induction t with
  | refl => rfl
  | tail a b ih =>
    have h1 := hF'.of_le b.1
    exact (ih h1 (hi.mono (Gal_anti (sup_le_sup_right b.1 _)))).trans
      (Pr.bc222 _ _ _ l ι R h1 hF' hE b (hR.mono (tower_le a)) hi)

lemma good_iff (C : W.GaloisRepCompatibility) (h : W.RC F E₀ π) (ι : Ql l ≃+* ℂ) :
    W.Good K F E₀ π ↔ W.Auto (K ⊔ F) E₀ l ι (W.r π l ι) :=
  ⟨C.good_all h ι, fun a => ⟨l, inferInstance, ι, a⟩⟩

lemma baseChange_with_local_properties (C : W.GaloisRepCompatibility) (Lc : W.Local Q) (Pr : W.AutomorphyTheorems) (hm : 0 < m) (hK : TR K)
    (h : W.RC F E₀ π) (t : Relation.ReflTransGen SolStep F F') (hF' : TR F') {L : Fld}
    (hd : LinearlyDisjointFromGalois F F' L) (hL : K ⊔ F ⊔ E₀ ≤ L) (hc : cyc l ≤ L)
    (hr : ∀ g ∈ Gal L, red (W.r π l ι) g = 1)
    (hi : Irr (Gal (K ⊔ F ⊔ E₀) ⊓ Gal (cyc l)) (red (W.r π l ι))) (hz : NoZeta l (K ⊔ F ⊔ E₀))
    (hi' : Irr (Gal (K ⊔ F' ⊔ E₀)) (gen (W.r π l ι))) :
    ∃ π', W.RC F' E₀ π' ∧ (W.Good K F E₀ π ↔ W.Good K F' E₀ π') ∧
      (∀ g ∈ Gal (F' ⊔ E₀) ⊓ Gal L, red (W.r π' l ι) g = 1) ∧
      Irr (Gal (K ⊔ F' ⊔ E₀) ⊓ Gal (cyc l)) (red (W.r π' l ι)) ∧ NoZeta l (K ⊔ F' ⊔ E₀) ∧
      (W.w0 π → W.w0 π') ∧ ∀ P : Ideal Zb, P.IsMaximal → (W.unr π P → W.unr π' P) ∧
        (W.pd l (F ⊔ E₀) P (W.r π l ι) → W.pd l (F' ⊔ E₀) P (W.r π' l ι)) := by
  have hle := tower_le t
  have l1 : F' ⊔ E₀ ≤ K ⊔ F' ⊔ E₀ := sup_le_sup_right le_sup_right _
  have l2 : F ⊔ E₀ ≤ F' ⊔ E₀ := sup_le_sup_right hle _
  obtain ⟨π', h', e⟩ := (auto_tower Pr h.2.1 t hF' (C.adm h ι) (hi'.mono (Gal_anti l1))).1
    ⟨π, h, .refl _ _⟩
  have hd' : LinearlyDisjointFromGalois (K ⊔ F ⊔ E₀) (K ⊔ F' ⊔ E₀) L := fun g hg => by
    obtain ⟨a, ha, hb⟩ := hd g (Gal_sup_le_right (Gal_sup_le_left hg))
    have : a ∈ Gal (K ⊔ F ⊔ E₀) := by simpa using mul_mem hg (inv_mem (Gal_anti hL hb))
    exact ⟨a, mem_Gal_sup.2 ⟨mem_Gal_sup.2 ⟨Gal_sup_le_left (Gal_sup_le_left this), ha⟩,
      Gal_sup_le_right this⟩, hb⟩
  have hom := (C.isRep h ι).1.red
  have i1 : Irr (Gal (K ⊔ F' ⊔ E₀) ⊓ Gal (cyc l)) (red (W.r π l ι)) := hi.of_im fun g hg => by
    obtain ⟨a, ha, hb⟩ := hd' g hg.1
    refine ⟨a, ⟨ha, by simpa using (Gal (cyc l)).mul_mem hg.2 (inv_mem (Gal_anti hc hb))⟩, ?_⟩
    have := hom a (Gal_anti (l2.trans l1) ha) _
      (Gal_anti ((sup_le_sup_right le_sup_right _).trans hL) hb)
    rw [hr _ hb, mul_one, mul_inv_cancel_left] at this
    exact this.symm
  have eO := lattice hm e (i1.mono (inf_le_left.trans (Gal_anti l1)))
  refine ⟨π', h', ?_, fun g hg => eO.red.one hg.1 (hr g hg.2),
    i1.iso (eO.red.mono (inf_le_left.trans (Gal_anti l1))),
    hz.disj fun g hg => (hd' g hg).imp fun a h => ⟨h.1, Gal_anti hc h.2⟩, fun hw => ?_,
    fun P hP => ⟨fun hu => ?_, Lc.stable_potentiallyDiagonalisable l _ _ P _ _ l2 h'.fd (e.mono loc_le)⟩⟩
  · rw [good_iff C h ι, good_iff C h' ι, auto_tower Pr h.2.1 (tower_sup hK.1 t) (hK.sup hF')
      ((C.adm h ι).mono le_sup_right) hi']
    exact ⟨fun a => a.iso (e.symm.mono (Gal_anti l1)), fun a => a.iso (e.mono (Gal_anti l1))⟩
  · exact (C.w0 h' ι).2 fun P hP hl =>
      Lc.stable_eta l _ _ P _ _ l2 h'.fd (e.mono loc_le) ((C.w0 h ι).1 hw P hP hl)
  · by_cases hl : (l : Zb) ∈ P
    · exact (C.ueq h' ι hP hl).2
        (Lc.stable_cris l _ _ P _ _ l2 h'.fd (e.mono loc_le) ((C.ueq h ι hP hl).1 hu))
    · exact (C.unramified_iff_galoisRep_unramified h' ι hP hl).2 (e.unram (((C.unramified_iff_galoisRep_unramified h ι hP hl).1 hu).mono l2))

lemma big (C : W.GaloisRepCompatibility) (Lc : W.Local Q) (Pr : W.AutomorphyTheorems) (hm : 0 < m) (h : W.RC F E₀ π)
    (h' : W.RC F E₀ π') (hl : 2 * (m + 1) < l) (hz : NoZeta l (K ⊔ F ⊔ E₀))
    (hp : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → W.pd l (F ⊔ E₀) P (W.r π l ι))
    (hp' : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
      W.unr π' P ∧ W.pd l (F ⊔ E₀) P (W.r π' l ι))
    (e : Iso (Gal (F ⊔ E₀)) (red (W.r π l ι)) (red (W.r π' l ι)))
    (hi : Irr (Gal (K ⊔ F ⊔ E₀) ⊓ Gal (cyc l)) (red (W.r π l ι))) (hg : W.Good K F E₀ π') :
    W.Good K F E₀ π := by
  obtain ⟨πK, hK, eK⟩ := C.good_all h' ι hg
  have l1 : F ⊔ E₀ ≤ K ⊔ F ⊔ E₀ := sup_le_sup_right le_sup_right _
  have e1 := e.mono (Gal_anti l1)
  have eO := lattice hm eK ((hi.mono inf_le_left).iso e1)
  refine ⟨l, inferInstance, ι, Pr.big421 _ _ l ι _ πK hK hl hz ((C.adm h ι).mono le_sup_right)
    (fun P hP hlP => ⟨Lc.stable_potentiallyDiagonalisable l _ _ P _ _ l1 hK.fd (.refl _ _) (hp P hP hlP), ?_,
      Lc.stable_potentiallyDiagonalisable l _ _ P _ _ l1 hK.fd (eK.mono loc_le) (hp' P hP hlP).2⟩) (e1.trans eO.red) hi⟩
  exact (C.ueq hK ι hP hlP).2 (Lc.stable_cris l _ _ P _ _ l1 hK.fd (eK.mono loc_le)
    ((C.ueq h' ι hP hlP).1 (hp' P hP hlP).1))

lemma move (C : W.GaloisRepCompatibility) (Lc : W.Local Q) (Pr : W.AutomorphyTheorems) (hm : 0 < m) (h : W.RC F E₀ π)
    (hu : ∀ P : Ideal Zb, P.IsMaximal → Ine P ⊓ Gal F ≤ Gal E₀) (hl : 2 * (m + 1) < l)
    (hs : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal E₀)
    (hz : NoZeta l (K ⊔ F ⊔ E₀))
    (hp : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → W.unr π P ∧ W.pd l (F ⊔ E₀) P (W.r π l ι))
    (hi : Irr (Gal (K ⊔ F ⊔ E₀) ⊓ Gal (cyc l)) (red (W.r π l ι)))
    (A : Ideal Zb → Prop) (B : Finset ℕ) (O : Finset (Ideal Zb))
    (Φ : Ideal Zb → Rep m (Ol l) → Prop)
    (hA : ∀ P, A P → P.IsMaximal ∧ ¬ Off B P) (hAl : ∀ P, P.IsMaximal → (l : Zb) ∈ P → A P)
    (hO : ∀ P ∈ O, P.IsMaximal ∧ ∀ P', Same F P P' → ¬ A P')
    (hOO : ∀ P ∈ O, ∀ P' ∈ O, Same F P P' → P = P')
    (hcov : ∀ P, P.IsMaximal → ¬ W.unr π P → A P ∨ ∃ P' ∈ O, Same F P' P)
    (hΦ : ∀ P, A P ∨ P ∈ O → SplitAt P F E₀ ∧ ∃ ρ, Φ P ρ ∧ IsRep (loc (F ⊔ E₀) P) ρ ∧
      Iso (loc (F ⊔ E₀) P) (red ρ) (red (W.r π l ι)) ∧ ((l : Zb) ∈ P → W.pd l (F ⊔ E₀) P ρ ∧
        W.cris l (F ⊔ E₀) P ρ ∧ W.eta l (F ⊔ E₀) P ρ)) :
    ∃ π', W.RC F E₀ π' ∧ W.w0 π' ∧ (W.Good K F E₀ π ↔ W.Good K F E₀ π') ∧
      (∀ P, P.IsMaximal → ((l : Zb) ∈ P ∨ ∀ P', A P' ∨ P' ∈ O → ¬ Same F P' P) → W.unr π' P) ∧
      (∀ P, A P → ∃ P' ρ, A P' ∧ Same F P' P ∧ Φ P' ρ ∧ W.simB l (F ⊔ E₀) P' (W.r π' l ι) ρ) ∧
      ∀ P ∈ O, ∃ ρ, Φ P ρ ∧ W.simB l (F ⊔ E₀) P (W.r π' l ι) ρ := by
  classical
  obtain ⟨T, t1, t2, t3⟩ := reps h.1.1 A B hA
  have l1 : F ⊔ E₀ ≤ K ⊔ F ⊔ E₀ := sup_le_sup_right le_sup_right _
  have hex : ∀ P, ∃ ρ : Rep m (Ol l), A P ∨ P ∈ O → Φ P ρ ∧ IsRep (loc (F ⊔ E₀) P) ρ ∧
      Iso (loc (F ⊔ E₀) P) (red ρ) (red (W.r π l ι)) ∧ ((l : Zb) ∈ P → W.pd l (F ⊔ E₀) P ρ ∧
        W.cris l (F ⊔ E₀) P ρ ∧ W.eta l (F ⊔ E₀) P ρ) := fun P => by
    by_cases hP : A P ∨ P ∈ O
    · exact (hΦ P hP).2.imp fun _ h _ => h
    · exact ⟨1, fun h => (hP h).elim⟩
  choose ρ hρ using hex
  have hT : ∀ P ∈ T ∪ O, A P ∨ P ∈ O := fun P hP => (Finset.mem_union.1 hP).imp (t1 P) id
  have cov : ∀ P, A P → ∃ P' ∈ T ∪ O, Same F P' P := fun P hP =>
    (t3 P hP).imp fun _ h => ⟨Finset.mem_union_left _ h.1, h.2⟩
  obtain ⟨π', h', e, u, s⟩ := Pr.lev F E₀ l ι π (T ∪ O) ρ h hu hl hs (hz.mono l1)
    (fun P a b => (hp P a b).2) (hi.mono (inf_le_inf_right _ (Gal_anti l1)))
    (fun P hP => ⟨(hT P hP).elim (fun a => (hA P a).1) fun a => (hO P a).1, (hΦ P (hT P hP)).1⟩)
    (fun P hP P' hP' hs => by
      rcases Finset.mem_union.1 hP with a | a <;> rcases Finset.mem_union.1 hP' with b | b
      exacts [t2 P a P' b hs, ((hO P' b).2 P hs.symm (t1 P a)).elim,
        ((hO P a).2 P' hs (t1 P' b)).elim, hOO P a P' b hs])
    (fun P hP hh => by
      rcases hh.elim (fun a => Or.inl (hAl P hP a)) (hcov P hP) with a | ⟨P', a, b⟩
      exacts [cov P a, ⟨P', Finset.mem_union_right _ a, b⟩])
    (fun P hP => ⟨(hρ P (hT P hP)).2.1, (hρ P (hT P hP)).2.2.1,
      fun a => ((hρ P (hT P hP)).2.2.2 a).1⟩)
  have atl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → (W.unr π' P ∧
      W.pd l (F ⊔ E₀) P (W.r π' l ι)) ∧ W.eta l (F ⊔ E₀) P (W.r π' l ι) := fun P hP hlP => by
    obtain ⟨P', a, b⟩ := t3 P (hAl P hP hlP)
    have hl' := b.symm.nat hlP
    obtain ⟨x, y, z⟩ := Lc.simB_eq l _ P' _ _ hl' (s P' (Finset.mem_union_left _ a))
    obtain ⟨x', y', z'⟩ := (hρ P' (.inl (t1 P' a))).2.2.2 hl'
    have := Pr.same_l F E₀ π' l ι P' P h' b
    exact ⟨⟨C.unr_same _ _ _ _ _ h' b ((C.ueq h' ι (hA P' (t1 P' a)).1 hl').2 (y y')),
      this.1 (x x')⟩, this.2 (z z')⟩
  refine ⟨π', h', (C.w0 h' ι).2 fun P a b => (atl P a b).2,
    ⟨big C Lc Pr hm h' h hl hz (fun P a b => (atl P a b).1.2) hp e
      (hi.iso (e.symm.mono (inf_le_left.trans (Gal_anti l1)))),
    big C Lc Pr hm h h' hl hz (fun P a b => (hp P a b).2) (fun P a b => (atl P a b).1) e.symm hi⟩,
    fun P hP hh => hh.elim (fun a => (atl P hP a).1.1) fun a => u P hP fun P' b => a P' (hT P' b),
    fun P hP => ?_, fun P hP => ⟨ρ P, (hρ P (.inr hP)).1, s P (Finset.mem_union_right _ hP)⟩⟩
  obtain ⟨P', a, b⟩ := t3 P hP
  exact ⟨P', ρ P', t1 P' a, b, (hρ P' (.inl (t1 P' a))).1, s P' (Finset.mem_union_left _ a)⟩

end World
end AutomorphyLiftingStatement
end
section

open scoped NumberField Pointwise Matrix
open IsDedekindDomain CharactersWithLocalConditions

namespace AutomorphyLiftingStatement
namespace World
variable {m l : ℕ} [Fact l.Prime] {W : World m} {J : ℕ} {Q : ℕ → ℕ} {D : Data} {π π' : W.Cusp}

lemma flag_fin (C : W.GaloisRepCompatibility) (L : W.Local Q) (hm : 0 < m) {F E₀ : Fld} (h : W.RC F E₀ π)
    (hw : W.w0 π) (ι : Ql l ≃+* ℂ) {P : Ideal Zb} (hP : P.IsMaximal) (hs : W.st π P) :
    ∃ χ, Flag (loc (F ⊔ E₀) P) (W.r π l ι) χ ∧ ∃ n : ℕ, 0 < n ∧ ∀ g ∈ loc (F ⊔ E₀) P, χ g ^ n = 1 := by
  obtain ⟨χ, hχ, -⟩ := L.lemma71 l _ P _ h.fd hP ((C.isRep h ι).mono loc_le)
    (C.sp h ι hP hs fun _ => hw)
  obtain ⟨n, hn, hd⟩ := C.det_fin _ _ _ h hw l ι
  refine ⟨χ, hχ, m * n, Nat.mul_pos hm hn, fun g hg => Units.ext ?_⟩
  have := hd g hg.2
  rw [hχ.det hg] at this
  simpa [pow_mul] using this

lemma type_same (C : W.GaloisRepCompatibility) (ok : D.Ok m) (i : Fin 2) {P : Ideal Zb} (h : Same D.F (D.w i) P) :
    ∃ θ, Tame P (D.t i) θ ∧ ∀ π, W.InSteinbergTypeClass D π → W.typ π P (D.q i) θ := by
  obtain ⟨g, hg, rfl⟩ := h
  by_cases h0 : g ∈ Gal D.E₀
  · exact ⟨_, (ok.tame i).conj g, fun π a => (C.typeConjugate₂ _ _ _ _ _ _ g a.1 hg (a.2.2.2.1 i)).1 h0⟩
  · exact ⟨_, by simpa using ((ok.tame i).conj g).zpow (-1),
      fun π a => (C.typeConjugate₂ _ _ _ _ _ _ g a.1 hg (a.2.2.2.1 i)).2 h0⟩

lemma sim_all (C : W.GaloisRepCompatibility) (L : W.Local Q) (hm : 0 < m) (ok : D.Ok m) (hQ : ∀ i, Q (D.t i) < D.q i)
    (a : W.InSteinbergTypeClass D π) (a' : W.InSteinbergTypeClass D π') (ι : Ql l ≃+* ℂ)
    (e : Iso (Gal (D.F ⊔ D.E₀)) (red (W.r π l ι)) (red (W.r π' l ι))) {P : Ideal Zb}
    (hP : P.IsMaximal) : W.sim l (D.F ⊔ D.E₀) P (W.r π l ι) (W.r π' l ι) := by
  have r1 := (C.isRep a.1 ι).mono (loc_le (P := P))
  have r2 := (C.isRep a'.1 ι).mono (loc_le (P := P))
  have e' := e.mono (loc_le (P := P))
  have fd := a.1.fd
  by_cases hS : IsOverSetOrRamified D.F D.S₁ P
  ·
    obtain ⟨χ, h1, h2⟩ := flag_fin C L hm a.1 a.2.1 ι hP (a.2.2.1 P hP hS)
    obtain ⟨χ', h1', h2'⟩ := flag_fin C L hm a'.1 a'.2.1 ι hP (a'.2.2.1 P hP hS)
    exact L.prop72 l _ P _ _ χ χ' fd hP r1 r2 e' h1 h1' h2 h2'
  by_cases hv : ∃ i, Same D.F (D.w i) P
  · obtain ⟨i, hi⟩ := hv
    obtain ⟨θ, hθ, ht⟩ := type_same C ok i hi
    have hd := hi.dec ok.base.imaginaryQuadratic₂ (ok.deg i)
    by_cases hl : (l : Zb) ∈ P
    ·
      have hq : l = D.q i := prime_unique hP.ne_top Fact.out (ok.qp i) hl (hi.nat (ok.qw i))
      obtain ⟨s, hs⟩ := C.typeAtL l
      have := Fact.mk (ok.tp i)
      have hq0 : (D.q i : ZMod (D.t i)) ≠ 0 := fun h0 => ok.tq i i
        ((Nat.prime_dvd_prime_iff_eq (ok.tp i) (ok.qp i)).1 ((ZMod.natCast_eq_zero_iff _ _).1 h0))
      have h1 : D.t i ≡ 1 [MOD m] := ((Nat.modEq_iff_dvd' (ok.tp i).pos).2
        (ok.ord i ▸ ZMod.orderOf_dvd_card_sub_one hq0)).symm
      exact L.prop73 l (D.t i) _ P _ _ _ (ok.tp i) h1 (hq ▸ hQ i) (hq ▸ ok.ord i) hP hl fd hd
        ((hθ.pull ι).zpow s) r1 r2 e' (a.1.fld ▸ hs π a.1.pol ι P l θ hP hl a.2.1 (hq ▸ ht π a))
        (a'.1.fld ▸ hs π' a'.1.pol ι P l θ hP hl a'.2.1 (hq ▸ ht π' a'))
    ·
      obtain ⟨N, hN, hk⟩ := (hθ.pull ι).2.2.2
      have u : ∀ π, W.InSteinbergTypeClass D π → Unram (D.F ⊔ D.E₀ ⊔ N) P (gen (W.r π l ι)) := fun π a =>
        TypeAt.unram (a.1.fld ▸ (C.typeAwayFromL π a.1.pol l ι P _ _ θ hP hl (ok.tp i) (ok.ord i) hθ
          (a.1.fld ▸ hd)).1 (ht π a)) hk
      exact L.sim_unr l _ _ P _ _ le_sup_left (fd_sup fd hN) hP hl r1 r2 e' (u π a) (u π' a')
  push Not at hv
  have u1 := a.2.2.2.2 P hP hS hv
  have u2 := a'.2.2.2.2 P hP hS hv
  by_cases hl : (l : Zb) ∈ P
  ·
    have h1 : UnramAt P D.F := by_contra fun h => hS (.inr h)
    have h2 : m ^ 2 + 1 < l := by_contra fun h =>
      hS (.inl ⟨l, ok.base.small l Fact.out (not_lt.1 h), hl⟩)
    exact L.connects_of_fontaineLaffaille l _ P _ _ fd hP hl
      (fun g hg => mem_Gal_sup.2 ⟨h1 hg, ok.base.unram P hP ⟨hg, h1 hg⟩⟩) (by nlinarith) r1 r2 e'
      ((C.ueq a.1 ι hP hl).1 u1) ((C.ueq a'.1 ι hP hl).1 u2) ((C.w0 a.1 ι).1 a.2.1 P hP hl)
      ((C.w0 a'.1 ι).1 a'.2.1 P hP hl)
  ·
    exact L.sim_unr l _ _ P _ _ le_rfl fd hP hl r1 r2 e' ((C.unramified_iff_galoisRep_unramified a.1 ι hP hl).1 u1)
      ((C.unramified_iff_galoisRep_unramified a'.1 ι hP hl).1 u2)

lemma prop93_aux (H : W.Inputs J Q) (hm : 0 < m) {F K Kt : Fld} (ok : D.Ok m)
    (b : Bounds m J Q D F K Kt) (a : W.InSteinbergTypeClass D π) (a' : W.InSteinbergTypeClass D π') (ι : Ql l ≃+* ℂ)
    (e : Iso (Gal (D.F ⊔ D.E₀)) (red (W.r π l ι)) (red (W.r π' l ι))) (hg : W.Good K D.F D.E₀ π') :
    ∃ πK, W.RC (K ⊔ D.F) D.E₀ πK ∧
      Iso (Gal (K ⊔ D.F ⊔ D.E₀)) (gen (W.r π' l ι)) (gen (W.r πK l ι)) ∧
      Iso (Gal (K ⊔ D.F ⊔ D.E₀)) (red (W.r π l ι)) (red (W.r πK l ι)) ∧
      Adequate (red (W.r π l ι) '' (Gal (K ⊔ D.F ⊔ D.E₀) ⊓ Gal (cyc l) : Subgroup G)) ∧
      ∀ X, W.AutomorphyLiftingAt l X → X (K ⊔ D.F) D.E₀ (W.r π l ι) (W.r πK l ι) → W.Good K D.F D.E₀ π := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := b
  have C := H.compat
  obtain ⟨πK, hK, eK⟩ := C.good_all a'.1 ι hg
  have p := fun π a => H.p92 D F K Kt ok b1 b2 b3 b5 b6 (fun i => (b7 i).1) π a l ι
  have hle : D.F ⊔ D.E₀ ≤ K ⊔ D.F ⊔ D.E₀ := sup_le_sup_right le_sup_right _
  have eO := lattice hm eK ((p π' a').1.mono inf_le_left)
  have e1 := (e.mono (Gal_anti hle)).trans eO.red
  exact ⟨πK, hK, eK, e1, (p π a).2, fun X t x => ⟨l, inferInstance, ι, t _ _ ι _ πK x hK
    ((C.adm a.1 ι).mono le_sup_right) e1 (p π a).2 fun P hP _ =>
      H.loc.sim_res l _ _ P _ _ _ hle hK.fd (eO.mono loc_le)
        (sim_all C H.loc hm ok (fun i => (b7 i).2) a a' ι e hP)⟩⟩

theorem prop93 (H : W.Inputs J Q) (hm : 0 < m) (T : W.AutomorphyLiftingAllPrimes) : W.CongruentBaseChangeTransfer J Q fun _ => True := by
  intro D F K Kt ok b _ π π' a a' l _ ι e hg
  obtain ⟨πK, -, -, -, -, h⟩ := prop93_aux H hm ok b a a' ι e hg
  exact h _ (T l) trivial

theorem prop93_odd (H : W.Inputs J Q) (hm : 2 ≤ m) {pcr : LocPred m} (T : W.Odd pcr) :
    W.CongruentBaseChangeTransfer J Q NoOddPrimeRootOfUnity := by
  intro D F K Kt ok b hz π π' a a' l _ ι e hg
  have C := H.compat; have L := H.loc
  obtain ⟨πK, hK, eK, e1, ad, h⟩ := prop93_aux H (by omega) ok b a a' ι e hg
  have hle : D.F ⊔ D.E₀ ≤ K ⊔ D.F ⊔ D.E₀ := sup_le_sup_right le_sup_right _
  by_cases h2 : l = 2
  · subst h2; exact h _ T.two trivial
  by_cases hA : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ¬ IsOverSetOrRamified D.F D.S₁ P
  ·
    have pc : ∀ π, W.InSteinbergTypeClass D π → ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
        pcr l (D.F ⊔ D.E₀) P (W.r π l ι) := fun π a P hP hl => by
      by_cases hv : ∃ i, Same D.F (D.w i) P
      · obtain ⟨i, hi⟩ := hv
        obtain ⟨θ, -, ht⟩ := type_same C ok i hi
        obtain ⟨s, hs⟩ := C.typeAtL l
        exact T.potentiallyCrystalline_of_type l _ _ _ _ _ (a.1.fld ▸ hs π a.1.pol ι P _ θ hP hl a.2.1 (ht π a))
      · push Not at hv
        exact T.of_cris l _ _ _ ((C.ueq a.1 ι hP hl).1 (a.2.2.2.2 P hP (hA P hP hl) hv))
    exact h _ (T.tho17 l) fun P hP hl =>
      ⟨T.stable l _ _ P _ _ hle hK.fd (.refl _ _) (pc π a P hP hl),
        T.stable l _ _ P _ _ hle hK.fd (eK.mono loc_le) (pc π' a' P hP hl)⟩
  by_cases hB : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → IsOverSetOrRamified D.F D.S₁ P
  ·
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨ι₂⟩ := CellEstimates.HeckeCongruences.exists_iota 2
    have e2 : Iso (Gal (K ⊔ D.F ⊔ D.E₀)) (gen (W.r π' 2 ι₂)) (gen (W.r πK 2 ι₂)) :=
      hK.fld ▸ C.one_all π' πK a'.1.pol hK.pol (by rw [a'.1.fld, hK.fld]; exact hle) l ι
        (hK.fld ▸ eK) 2 ι₂
    refine ⟨l, inferInstance, ι, T.tho12 _ _ l ι _ πK h2 (hz l Fact.out h2) hK
      ((C.w0 hK ι).2 fun P hP hl => L.stable_eta l _ _ P _ _ hle hK.fd (eK.mono loc_le)
        ((C.w0 a'.1 ι).1 a'.2.1 P hP hl)) ((C.adm a.1 ι).mono le_sup_right) e1 ad
      fun P hP hl => ⟨?_, L.lemma71 l _ P _ hK.fd hP
        ((C.isRep a.1 ι).mono (loc_le.trans (Gal_anti hle))) (L.stable_special₂ l _ _ P _ _ hle hK.fd
          (.refl _ _) (C.sp a.1 ι hP (a.2.2.1 P hP (hB P hP hl)) fun _ => a.2.1))⟩⟩
    exact H.printed.sp_st πK hK.pol 2 ι₂ P hP
      (fun c => h2 (prime_unique hP.ne_top Fact.out Nat.prime_two hl c))
      (hK.fld ▸ L.stable_special₂ 2 _ _ P _ _ hle hK.fd (e2.mono loc_le)
        (C.sp a'.1 ι₂ hP (a'.2.2.1 P hP (hB P hP hl)) fun _ => a'.2.1))
  ·
    push Not at hB
    obtain ⟨P, hP, hl, hS⟩ := hB
    have h3 : m ^ 2 + 1 < l := by_contra fun h =>
      hS (.inl ⟨l, ok.base.small l Fact.out (not_lt.1 h), hl⟩)
    exact h _ (T.automorphyLiftingOddPrime l (by nlinarith) fun c => absurd (Nat.le_of_dvd (by omega) c) (by nlinarith))
      (hz l Fact.out h2)

end World
end AutomorphyLiftingStatement
end
