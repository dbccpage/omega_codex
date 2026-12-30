import Gln.AnabelianGeometry.CoveringTowers.Exact.Basic.Transpose
import Gln.AnabelianGeometry.CoveringTowers.Exact.Image.Transvections
import Gln.AnabelianGeometry.CoveringTowers.Exact.Pairing.Main
import Gln.AnabelianGeometry.CoveringTowers.Exact.Translation.Fibre

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Translation

open First Characters IsLocalRing

variable {p g n : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {Φ : Extension (SurfaceGroup p g) G} {M : Model Φ} {L : Type} [Field L]
  [Algebra (Reduced p (Layer Φ.kernel)) L] (P : M.complex.Fibre (genericPoint p (Layer Φ.kernel) L))
  {Z Z' : Module.End ℤ (Fin (M.complex.rank - 2) → L)} {D D' : Module.End (ZMod p) (DualModule Φ)}

local notation "Λ" => Iwasawa p (Layer (Extension.kernel Φ))
local notation "φ" => genericPoint p (Layer (Extension.kernel Φ)) L

variable (Z D) in
def IsAdjoint : Prop := ∀ m, ∃ m', Z (P.map m) = P.map m' ∧ ∀ t, M.duality t m' = M.duality (D t) m

variable {P}

theorem IsAdjoint.mul (h : IsAdjoint P Z D) (h' : IsAdjoint P Z' D') : IsAdjoint P (Z * Z') (D' * D) := by
  choose f e₁ e₂ using h
  choose f' e₁' e₂' using h'
  exact fun m => ⟨f (f' m), by simp [e₁, e₂, e₁', e₂']⟩

theorem IsAdjoint.add (h : IsAdjoint P Z D) (h' : IsAdjoint P Z' D') : IsAdjoint P (Z + Z') (D + D') := by
  choose f e₁ e₂ using h
  choose f' e₁' e₂' using h'
  exact fun m => ⟨f m + f' m, by simp [e₁, e₂, e₁', e₂']⟩

theorem IsAdjoint.neg (h : IsAdjoint P Z D) : IsAdjoint P (-Z) (-D) := by
  choose f e₁ e₂ using h
  exact fun m => ⟨-f m, by simp [e₁, e₂]⟩

variable (P) (A : Subalgebra (ZMod p) (Module.End (ZMod p) (DualModule Φ)))

def adjoints : Subring (Module.End ℤ (Fin (M.complex.rank - 2) → L)) where
  carrier := {Z | ∃ D ∈ A, IsAdjoint P Z D}
  zero_mem' := ⟨0, A.zero_mem, fun _ => ⟨0, by simp⟩⟩
  one_mem' := ⟨1, A.one_mem, fun m => ⟨m, by simp⟩⟩
  add_mem' := fun ⟨_, h, e⟩ ⟨_, h', e'⟩ => ⟨_, A.add_mem h h', e.add e'⟩
  mul_mem' := fun ⟨_, h, e⟩ ⟨_, h', e'⟩ => ⟨_, A.mul_mem h' h, e.mul e'⟩
  neg_mem' := fun ⟨_, h, e⟩ => ⟨_, A.neg_mem h, e.neg⟩

variable [IsFractionRing (Reduced p (Layer Φ.kernel)) L]

theorem map_eq_iff_duality {m m' : M.complex.module} :
    P.map m = P.map m' ↔ ∀ t, M.duality t m = M.duality t m' := by
  simpa only [map_sub, sub_eq_zero] using
    (map_eq_zero_iff_nsmul P (m := m - m')).trans M.forall_duality_eq_zero_iff.symm

theorem exists_isAdjoint (hq : ∀ (a : Λ) t, D (a ^ p ^ n • t) = a ^ p ^ n • D t)
    (hD : ¬ ∀ (a : Λ) t, D (a • t) = a • D t) : ∃ Z, IsAdjoint P Z D ∧
      (∀ (a : L) v, Z (a ^ p ^ n • v) = a ^ p ^ n • Z v) ∧ ¬ ∀ (a : L) v, Z (a • v) = a • Z v := by
  have H (m) : ∃ m', ∀ t, M.duality t m' = M.duality (D t) m :=
    M.exists_duality_apply_eq ⟨⟨fun t => M.duality (D t) m, by simp⟩, by simp⟩
  choose f hf using H
  have key (a : Λ) : (∀ m, P.map (f (a • m)) = φ a • P.map (f m)) ↔ ∀ t, D (a • t) = a • D t := by
    simp only [← P.map.map_smulₛₗ, map_eq_iff_duality, hf, ← M.duality_smul]
    exact ⟨fun h t => M.duality_ext fun m => (h m t).symm, fun h m t => by rw [h]⟩
  obtain ⟨Z, hZ, hZq⟩ := exists_extension P (NeZero.ne (p ^ n))
    (.mk' (fun m => P.map (f m)) fun m m' => by rw [← map_add, map_eq_iff_duality]; simp [hf])
    fun a => map_pow φ a _ ▸ (key _).2 (hq a)
  replace hZ (m) : Z (P.map m) = P.map (f m) := hZ m
  exact ⟨Z, fun m => ⟨_, hZ m, hf m⟩, hZq, fun h => hD fun a => (key a).1 fun m => by
    rw [← hZ, ← hZ, P.map.map_smulₛₗ, h]⟩

variable (h : Setting ρ Φ) (O : OpenSubgroup Φ.group)
include h

theorem eventually_isAdjoint (B : M.Pairing ρ) {ι : L →+* L}
    (hι : ∀ a, φ (Iwasawa.map p (.inv _) a) = ι (φ a)) (hιι : ∀ z, ι (ι z) = z)
    {β : (Fin (M.complex.rank - 2) → L) →ₗ[L] (Fin (M.complex.rank - 2) → L) →ₛₗ[ι] L}
    (hβ : ∀ v w, φ (B.form v w) = β (P.map v) (P.map w)) {u : Fin (M.complex.rank - 2) → L}
    (hu : β u u = 0) : ∀ᶠ a in small ι (φ).range, ∃ e ∈ O,
      IsAdjoint P (1 + logTransvection β u a) (act e⁻¹) ∧ IsAdjoint P (1 - logTransvection β u a) (act e) := by
  obtain ⟨j, hj⟩ := Image.exists_transvection h B O
  obtain ⟨d, m, hd, hm⟩ := exists_map_eq_smul P u
  obtain ⟨c, hc, hc₀⟩ : ∃ c ∈ Iwasawa.augmentationIdeal p (Layer Φ.kernel) ^ j, φ c ≠ 0 :=
    ⟨_, Ideal.pow_mem_pow (M.complex.param_mem ⟨0, M.complex.rank_pos⟩) j, by
      rw [map_pow]
      exact pow_ne_zero _ (mt genericPoint_eq_zero.1 (M.not_dvd_param _))⟩
  refine ⟨φ (c * d) * ι (φ (c * d)), mul_mem ⟨_, rfl⟩ ⟨_, hι _⟩, by simp [hc₀, hd],
    by rw [map_mul ι, hιι, mul_comm], ?_⟩
  rintro _ ⟨a, rfl⟩ ha
  obtain ⟨e, he, -, H⟩ := hj (c * (Iwasawa.map p (.inv _) c * a)) (Ideal.mul_mem_right _ _ hc)
    ((genericPoint_eq_zero (L := L)).1 (by simp only [map_sub, map_mul, hι, hιι, ha]; ring)) m
    ((genericPoint_eq_zero (L := L)).1 (by simp [hβ, hm, hu]))
  have key (v) : (1 + logTransvection β u (φ (c * d) * ι (φ (c * d)) * φ a)) (P.map v) =
      P.map (M.action.rep e v) := by
    obtain ⟨w, hw⟩ := H v
    rw [hw, map_add, (map_eq_zero_iff_nsmul P).2 ⟨w, rfl⟩]
    simp [hι, hβ, hm]
    module
  refine ⟨e, he, fun v => ⟨_, key v, fun t => M.duality_rep ..⟩,
    fun v => ⟨M.action.rep e⁻¹ v, ?_, fun t => (M.duality_act ..).symm⟩⟩
  conv_lhs => rw [← M.action.rep.self_inv_apply e v, ← key]
  simp [hu]

variable (hq : ∀ (a : Iwasawa p (Layer Φ.kernel)) t, D (a ^ p ^ n • t) = a ^ p ^ n • D t)
  (hD : ¬ ∀ (a : Iwasawa p (Layer Φ.kernel)) t, D (a • t) = a • D t)
  (hA : ∀ e ∈ O, ∀ Z ∈ insert D (A : Set _), act e * Z * act e⁻¹ - Z ∈ A)
include hq hD hA

include P in
theorem exists_transpose_mem (f : Module.End Λ M.complex.module) :
    ∃ d, ¬(p : Λ) ∣ d ∧ ∀ a : Λ, M.transpose (a • d • f) ∈ A := by
  have : CharP L p := IsFractionRing.charP_of_isFractionRing (Reduced p (Layer Φ.kernel)) p
  obtain ⟨B⟩ := pairingStep h M
  obtain ⟨ι, hι, hιι, hR⟩ := exists_involution p L (Layer Φ.kernel)
  obtain ⟨β, hβ, hU⟩ := exists_isUnitarySpace h.ne_two B P hι hιι
  obtain ⟨Z, hZ, hZq, hZD⟩ := exists_isAdjoint P hq hD
  obtain ⟨_, ⟨d, rfl⟩, hd, H⟩ := exists_smul_mem hR (adjoints P A) hU
    (exists_finite_closure_eq_top p (Layer Φ.kernel) L) hZq hZD
    (fun u hu => (eventually_isAdjoint P h O B hι hιι hβ hu).mono fun a ⟨e, he, h₁, h₂⟩ Y hY => by
      obtain ⟨X, hX, hY⟩ : ∃ X ∈ insert D (A : Set _), IsAdjoint P Y X := by
        obtain rfl | ⟨X, hX, hY⟩ := hY
        exacts [⟨D, .inl rfl, hZ⟩, ⟨X, .inr hX, hY⟩]
      refine ⟨_, hA e he X hX, ?_⟩
      rw [sub_eq_add_neg _ X, sub_eq_add_neg _ Y]
      exact ((h₁.mul hY).mul h₂).add hY.neg) (P.matrix f).mulVecLin
  refine ⟨d, mt genericPoint_eq_zero.2 hd, fun a => ?_⟩
  obtain ⟨X, hX, e⟩ := H _ ⟨a, rfl⟩
  convert hX using 1
  refine LinearMap.ext fun t => M.duality_ext fun m => ?_
  obtain ⟨m', e₁, e₂⟩ := e m
  rw [← e₂, M.duality_transpose]
  refine (map_eq_iff_duality P).1 ?_ t
  simp [← e₁, P.map_apply f]
  module

variable (M) in
theorem exists_pow_transpose_mem :
    ∃ k, ∀ a ∈ maximalIdeal Λ ^ k, ∀ f : Module.End Λ M.complex.module, M.transpose (a • f) ∈ A := by
  obtain ⟨P⟩ := M.nonempty_genericFibre (FractionRing (Reduced p (Layer Φ.kernel)))
  choose d hd H using exists_transpose_mem P A h O hq hD hA
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := Λ) (M := Module.End Λ M.complex.module)
  let I : Ideal Λ :=
    { carrier := {a | ∀ f : Module.End Λ M.complex.module, M.transpose (a • f) ∈ A}
      zero_mem' := by simp
      add_mem' := fun ha hb f => by rw [add_smul, map_add]; exact A.add_mem (ha f) (hb f)
      smul_mem' := fun c a ha f => by rw [smul_assoc, smul_comm]; exact ha _ }
  refine exists_maximalIdeal_pow_le h.liesOver O (I := I) (ν := ∏ f ∈ S, d f) (fun f => ?_) (fun f => ?_)
    ((Iwasawa.prime_p p _).not_dvd_finsetProd fun f _ => hd f) fun e he a ha f => ?_
  · rw [M.transpose_eq_zero_iff.2 ⟨f, Nat.cast_smul_eq_nsmul ..⟩]
    exact A.zero_mem
  · obtain ⟨c, -, rfl⟩ := Submodule.mem_span_finset.1 (hS.ge (x := f) trivial)
    rw [Finset.smul_sum, map_sum]
    refine A.sum_mem fun f hf => ?_
    obtain ⟨b, hb⟩ := Finset.dvd_prod_of_mem d hf
    rw [hb, smul_smul, mul_rotate, mul_smul]
    exact H f _
  · have := A.add_mem (hA e he _ (.inr (ha (M.conj e⁻¹ f)))) (ha (M.conj e⁻¹ f))
    rw [sub_add_cancel] at this
    convert this using 1
    refine LinearMap.ext fun t => M.duality_ext fun m => ?_
    simp [M.duality_act, M.action.semilinear]

end MainClauses.AnabelianReciprocity.Tower.Exact.Translation
