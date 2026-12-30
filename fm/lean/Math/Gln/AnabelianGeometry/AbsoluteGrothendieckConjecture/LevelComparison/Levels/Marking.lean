import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Subgroups.Conjugation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.SufficientConditions.QuotientMarking
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.ProPGroups.PadicPowers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.PadicPowers

namespace AbsoluteGrothendieck.LevelTreeComparison.Lv
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.LevelTreeComparison.Ba
open AbsoluteGrothendieck.CrossedProductTowers.CP AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.SufficientConditions
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
theorem cyc_conj_eq_of_cyc_eq {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] {a b : F} (t : F) (h : Cyc a = Cyc b) :
    Cyc (t * a * t⁻¹) = Cyc (t * b * t⁻¹) := by
  ext z; rw [mem_cyc_conj_iff_conj_mem_cyc, mem_cyc_conj_iff_conj_mem_cyc, h]
variable (p : ℕ) [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} [CompactSpace π.ker]
  {F1 : Type} [Group F1] [TopologicalSpace F1] [IsTopologicalGroup F1] [CompactSpace F1]
  [T2Space F1] [TotallyDisconnectedSpace F1] {U0 U : Subgroup π.ker} {q : U →* F1}
  {n n1 : ℕ} {x : Fin n → π.ker} {y : Fin n1 → F1} {cb : Fin n1 → Fin n} {tb : Fin n1 → π.ker}

omit [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] in
theorem levelImage_key (e : E) (N : Subgroup π.ker) (hO : IsOpen (N : Set π.ker)) : ∃ a : ℕ, a.Coprime N.index ∧
    (∀ ζ : Qb p, ζ ^ N.index = 1 → (π e : padicAbsGaloisGroup p) ζ = ζ ^ a) := by
  have : Finite (π.ker ⧸ N) := N.quotient_finite_of_isOpen hO
  have h0 : N.index ≠ 0 := N.index_ne_zero_of_finite
  have : NeZero N.index := ⟨h0⟩
  have : NeZero ((N.index : ℕ) : Qb p) := ⟨Nat.cast_ne_zero.2 h0⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) N.index
  have h1 : IsPrimitiveRoot ((π e : padicAbsGaloisGroup p) ζ) N.index := hζ.map_of_injective (π e : padicAbsGaloisGroup p).injective
  obtain ⟨a, -, ha⟩ := hζ.eq_pow_of_pow_eq_one h1.pow_eq_one
  refine ⟨a, (hζ.pow_iff_coprime (Nat.pos_of_ne_zero h0) a).1 (ha ▸ h1), fun ξ hξ => ?_⟩
  obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hξ
  rw [map_pow, ← ha, ← pow_mul, ← pow_mul, mul_comm]

theorem exists_conj_cusp_cyclotomic_power (hP : ProP p F1) (hM : ProfiniteSurfaceGroupLocal.MkAll p π x) (hU : IsOpen (U : Set π.ker)) (hq : Continuous q)
    (hL : ProfiniteSurfaceGroupLocal.ListsCuspDoubleCosets x U cb tb) (hI : ProfiniteSurfaceGroupLocal.Img x q cb tb y) (e : E) (hUe : U = cE π e U0) (c : Fin n) (t : π.ker)
    (v : U) (hv : (v : π.ker) = MulAut.conjNormal e (ProfiniteSurfaceGroupLocal.cu U0 t (x c))) :
    ∃ (b : Fin n1) (s : F1), IsPadicPower₄ p (y b) (chE π e) (s⁻¹ * q v * s) := by
  obtain ⟨f, hf⟩ := hM e c
  set ψ : MulAut π.ker := MulAut.conjNormal e with hψ
  have key : ∀ N : Subgroup π.ker, N.Normal → IsOpen (N : Set π.ker) → ∃ a : ℕ,
      (∀ ζ : Qb p, ζ ^ N.index = 1 → (π e : padicAbsGaloisGroup p) ζ = ζ ^ a) := fun N _ hO => (levelImage_key p e N hO).imp fun _ h => h.2
  set w : π.ker := f * ψ (x c) * f⁻¹ with hw
  have hwc : w ∈ Cyc (x c) := mem_procyclic_of_forall_open_normal fun N hN hO => (key N hN hO).imp fun a h => hf N hN hO a h
  have hcw : x c ∈ Cyc w := mem_procyclic_of_forall_open_normal fun N hN hO => by
    obtain ⟨a, h1, h2⟩ := levelImage_key p e N hO
    have k1 := (QuotientGroup.eq_one_iff _).2 (hf N hN hO a h2)
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_eq_one, QuotientGroup.mk_pow] at k1
    obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime (x := (x c : π.ker ⧸ N))
      (h1.coprime_dvd_right (orderOf_dvd_natCard _))
    refine ⟨m, (QuotientGroup.eq_one_iff _).1 ?_⟩
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_pow, k1, hm, mul_inv_cancel]
  have hcc : Cyc w = Cyc (x c) :=
    le_antisymm (procyclic_le_of_isClosed₄ (Subgroup.isClosed_topologicalClosure _) hwc) (procyclic_le_of_isClosed₄ (Subgroup.isClosed_topologicalClosure _) hcw)
  obtain ⟨b', ⟨e0, u, hu, z, hz, e1⟩, -⟩ := hL c (ψ t * f⁻¹)
  subst e0
  obtain ⟨m, hm0⟩ : ∃ m : ℕ, m = U0.relIndex (Subgroup.zpowers (t * x (cb b') * t⁻¹)) := ⟨_, rfl⟩
  have e5 : ψ (t * x (cb b') * t⁻¹) = u * (tb b' * w * (tb b')⁻¹) * u⁻¹ := by
    have hzw : z * w = w * z := mul_comm_of_mem_cyc₃ (x (cb b')) hz hwc
    calc ψ (t * x (cb b') * t⁻¹) = (ψ t * f⁻¹) * w * (ψ t * f⁻¹)⁻¹ := by
          rw [hw, map_mul, map_mul, map_inv]; group
      _ = u * tb b' * (z * w) * (u * tb b' * z)⁻¹ := by rw [e1]; group
      _ = _ := by rw [hzw]; group
  have hm : ProfiniteSurfaceGroupLocal.cu U (tb b') (x (cb b')) = (tb b' * x (cb b') * (tb b')⁻¹) ^ m := by
    rw [ProfiniteSurfaceGroupLocal.cu]; congr 1
    rw [← relIndex_cyc_eq_relIndex_zpowers _ U hU, ← cyc_conj_eq_of_cyc_eq _ hcc, relIndex_cyc_eq_relIndex_zpowers _ U hU, hm0,
      ← Subgroup.relIndex_map_map_of_injective (f := ψ.toMonoidHom) U0 _ ψ.injective, MonoidHom.map_zpowers,
      ← Subgroup.relIndex_map_map_of_injective (f := (MulAut.conj u).toMonoidHom) U _ (MulAut.conj u).injective,
      MonoidHom.map_zpowers]
    congr 1
    · exact (cj_eq_self_of_mem hu).trans hUe
    · exact congrArg _ e5.symm
  have hv0 := cu_mem_of_isOpen hU (tb b') (x (cb b'))
  have hy : q ⟨_, hv0⟩ = y b' := hI b' _ rfl
  have e3 : (v : π.ker) = u * (tb b' * w ^ m * (tb b')⁻¹) * u⁻¹ := by
    rw [hv, ProfiniteSurfaceGroupLocal.cu, ← hm0, map_pow, e5, conj_pow, conj_pow]
  have hv1 : tb b' * w ^ m * (tb b')⁻¹ ∈ U := by
    have := U.mul_mem (U.mul_mem (U.inv_mem hu) v.2) hu
    rw [e3] at this
    simpa [mul_assoc] using this
  obtain ⟨uu, hc, h1⟩ := PuncturedLineInertia.ProPGroups.proPPadicPowers_holds p F1 (y b') hP
  refine ⟨b', q ⟨u, hu⟩, uu, hc, h1, ?_⟩
  rw [show v = ⟨u, hu⟩ * ⟨_, hv1⟩ * ⟨u, hu⟩⁻¹ from Subtype.ext e3, map_mul, map_mul, map_inv, ← mul_assoc, ← mul_assoc,
    inv_mul_cancel, one_mul, inv_mul_cancel_right, chE]
  symm
  refine eq_of_forall_open_normal_mul_inv_mem fun N1 hN1 hO1 => ?_
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hU.isOpenEmbedding_subtypeVal.isOpenMap _ (hO1.preimage hq)) ⟨1, by simp, rfl⟩
  have hNn := N.isNormal'
  have hN' : ∀ v : U, (v : π.ker) ∈ N.toSubgroup → ((q v : F1) : F1 ⧸ N1) = 1 := fun v hv => by
    obtain ⟨v', h', h''⟩ := hN hv
    rw [← show v' = v from Subtype.ext h'']
    exact (QuotientGroup.eq_one_iff _).2 h'
  obtain ⟨a, ha⟩ := key N.toSubgroup hNn N.isOpen
  have k1 := (QuotientGroup.eq_one_iff _).2 (hf N.toSubgroup hNn N.isOpen a ha)
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_eq_one] at k1
  have k2 : ((q ⟨_, hv1⟩ : F1) : F1 ⧸ N1) = ((y b' : F1) : F1 ⧸ N1) ^ a := by
    have h := hN' (⟨_, hv1⟩ * (⟨_, hv0⟩ ^ a)⁻¹) ((QuotientGroup.eq_one_iff _).1 (by
      change ((tb b' * w ^ m * (tb b')⁻¹ * (ProfiniteSurfaceGroupLocal.cu U (tb b') (x (cb b')) ^ a)⁻¹ : π.ker) : π.ker ⧸ N.toSubgroup) = 1
      clear_value w
      rw [hm, ← pow_mul, conj_pow]
      simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_pow] at k1 ⊢
      rw [k1, ← pow_mul, mul_comm a m, mul_inv_cancel]))
    rw [map_mul, map_inv, map_pow, hy, QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_eq_one] at h
    exact h
  have k3 : ((y b' : F1) : F1 ⧸ N1) ^ N.toSubgroup.index = 1 := by
    have h := hN' (⟨_, hv0⟩ ^ N.toSubgroup.index) (N.toSubgroup.pow_index_mem _)
    rwa [map_pow, hy] at h
  obtain ⟨k, hk1⟩ := hP N1 hO1 hN1
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).1
    (hk1 ▸ orderOf_dvd_natCard ((y b' : F1) : F1 ⧸ N1) : orderOf ((y b' : F1) : F1 ⧸ N1) ∣ p ^ k)
  have k4 : p ^ i ∣ N.toSubgroup.index := hi ▸ orderOf_dvd_of_pow_eq_one k3
  have : NeZero (p ^ i) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have : NeZero ((p ^ i : ℕ) : Qb p) := ⟨Nat.cast_ne_zero.2 (NeZero.ne _)⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) (p ^ i)
  have k5 := (ha ζ ((hζ.pow_eq_one_iff_dvd _).2 k4)).symm.trans (padicCyclotomicChar_bar i ζ hζ.pow_eq_one (π e : padicAbsGaloisGroup p))
  have k6 : a ≡ (PadicInt.toZModPow i ((padicCyclotomicChar (π e : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p])).val [MOD p ^ i] := by
    have h := (hζ.isOfFinOrder (NeZero.ne _)).pow_eq_pow_iff_modEq.1 k5
    rwa [← hζ.eq_orderOf] at h
  have k7 := mk_padicInt_hom_eq_pow_of_modEq p uu hc N1 hO1 i a _ (by rw [h1, ← hi, pow_orderOf_eq_one]) k6
  refine (QuotientGroup.eq_one_iff _).1 ?_
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, k2, k7, h1, mul_inv_cancel]

end
end AbsoluteGrothendieck.LevelTreeComparison.Lv
