import Gln.AnabelianGeometry.CoveringTowers.Exact.Example.Laurent
import Gln.AnabelianGeometry.CoveringTowers.Exact.Example.Prym
import Gln.AnabelianGeometry.CoveringTowers.Exact.Example.Reidemeister
import Gln.AnabelianGeometry.CoveringTowers.Exact.Statement
import Gln.AnabelianGeometry.CoveringTowers.Profinite.Level

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Example

open Function Matrix PadicInt Tower.Profinite
open scoped commutatorElement

variable {p g : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {Φ : Extension (SurfaceGroup p g) G}

theorem exists_apply_presentation (φ : relatorStabilizer p g) : ∃ α : ContinuousAut (SurfaceGroup p g),
    ∀ u, α (SurfaceGroup.presentation p g u) = SurfaceGroup.presentation p g (φ.1 u) := by
  have hs := SurfaceGroup.presentation_surjective p g
  obtain ⟨ψ, hψ⟩ : ∃ ψ : SurfaceGroup p g →ₜ* SurfaceGroup p g,
      ∀ u, ψ (SurfaceGroup.presentation p g u) = SurfaceGroup.presentation p g (φ.1 u) :=
    ⟨_, descend_apply _ hs ((SurfaceGroup.presentation p g).comp (toHom φ)) <|
      (SurfaceGroup.ker_presentation p g).le.trans <| consequences_le (isClosed_ker _) <|
        (congrArg (SurfaceGroup.presentation p g) φ.2).trans
          ((SurfaceGroup.ker_presentation p g).ge (mem_consequences _))⟩
  have h : Surjective ψ := (hs.comp φ.1.equiv.surjective).forall.2 fun u => ⟨_, hψ u⟩
  exact ⟨.of (equivOfBijective ψ ⟨IsTopologicallyFG.injective_of_surjective ψ h, h⟩), hψ⟩

section Presentation

variable (θ : FreeProP p (Fin g ⊕ Fin g) →ₜ* Φ.kernel)

def inducingPairs : Subgroup (relatorStabilizer p g × Φ.group) where
  carrier := {a | ∀ u, MulAut.conjNormal a.2 (θ u) = θ (a.1.1 u)}
  one_mem' u := by rw [Prod.snd_one, map_one]; rfl
  mul_mem' ha hb u := by rw [Prod.snd_mul, map_mul, MulAut.mul_apply, hb, ha]; rfl
  inv_mem' {a} ha u := by
    rw [Prod.snd_inv, map_inv, MulAut.inv_apply, MulEquiv.symm_apply_eq, ha]
    simp

theorem div_mem_derived {φ : relatorStabilizer p g} (h : φ ∈ torelli p g) (u : FreeProP p (Fin g ⊕ Fin g)) :
    (θ (φ.1 u / u) : Φ.group) ∈ derived Φ.kernel 1 :=
  map_mem_derived ((subtypeMap _).comp θ) (fun x _ => (θ x).2) <| (exponents_eq_zero_iff _).1 <| by
    rw [div_eq_mul_inv, exponents_mul, exponents_inv, h, add_neg_cancel]

theorem exists_mem_derived (hρ : Φ.LiesOver ρ) (hθ : Surjective θ) (h : ∀ φ, ∃ e, (φ, e) ∈ inducingPairs θ)
    {φ : relatorStabilizer p g} (hφ : φ ∈ ⁅torelli p g, torelli p g⁆) :
    ∃ n ∈ derived (ρ.hom.comp Φ.proj).toMonoidHom.ker 1, (φ, n) ∈ inducingPairs θ := by
  obtain ⟨f, hf, hρ⟩ := hρ
  choose e he using h
  have hK {ψ} (hψ : ψ ∈ torelli p g) : e ψ ∈ (ρ.hom.comp Φ.proj).toMonoidHom.ker := by
    refine ext_iff_mulVec.2 ((Multiplicative.toAdd.surjective.comp (hf.comp hθ)).forall.2 fun u => ?_)
    have h := Layer.apply_eq_one f (div_mem_derived θ hψ u)
    rw [map_div, map_div, div_eq_one, ← he ψ u] at h
    simpa [h] using (hρ (e ψ) (θ u)).symm
  have h : ⁅torelli p g, torelli p g⁆ ≤ (inducingPairs θ ⊓
      (derived (ρ.hom.comp Φ.proj).toMonoidHom.ker 1).comap (.snd _ _)).map (.fst _ _) :=
    Subgroup.commutator_le.2 fun a ha b hb => ⟨⁅(a, e a), (b, e b)⁆,
      ⟨(inducingPairs θ).commutator_le_self (Subgroup.commutator_mem_commutator (he a) (he b)),
        commutator_mem_derived (hK ha) (hK hb)⟩, rfl⟩
  obtain ⟨a, ha, rfl⟩ := h hφ
  exact ⟨a.2, ha.2, ha.1⟩

end Presentation

theorem exists_measure {ρ : FullRepresentation p (g + 3) G} {Φ : Extension (SurfaceGroup p (g + 3)) G}
    (hρ : Φ.LiesOver ρ) {i : SurfaceGroup p (g + 3) ≃ₜ* Φ.kernel} (hi : Surjective (ContinuousAut.conjugation i))
    {A : Type} [CommGroup A] [TopologicalSpace A] [DiscreteTopology A] (χ : Φ.kernel →ₜ* A) {t : A}
    (hχ : ∀ l, χ (i (SurfaceGroup.gen p _ l)) = if l = .inl 0 then t else 1) :
    ∃ n ∈ derived (ρ.hom.comp Φ.proj).toMonoidHom.ker 1, ∃ τ : Iwasawa p Φ.kernel,
      Iwasawa.eval p (MonoidAlgebra.of ℤ_[p] A) (isOpen_discrete _) (Iwasawa.map p χ τ) =
        laurentTrace p (2 * g + 4) t ∧
      ∀ (N : Subgroup Φ.group) [N.Normal] (W : OpenNormalSubgroup Φ.kernel), IsOpenIn N Φ.kernel →
        W.toSubgroup = N.subgroupOf Φ.kernel → derived Φ.kernel 1 ≤ N → ∀ z : Φ.kernel,
          homologyTrace p N (z * n) = 2 + N.relIndex Φ.kernel *
            algebraMap ℤ_[p] _ ((Iwasawa.proj p W τ).coeff (z : Φ.kernel ⧸ W.toSubgroup)⁻¹) := by
  let θ := (i : SurfaceGroup p (g + 3) →ₜ* Φ.kernel).comp (SurfaceGroup.presentation p _)
  have hθ : Surjective θ := i.surjective.comp (SurfaceGroup.presentation_surjective p _)
  have hker : θ.toMonoidHom.ker = consequences (relator p (g + 3)) :=
    Subgroup.ext fun u =>
      (map_eq_one_iff i i.injective).trans (SetLike.ext_iff.1 (SurfaceGroup.ker_presentation p _) u)
  have hπ (l) : χ.comp θ (FreeProP.gen p l) = if l = .inl 0 then t else 1 := by simp [θ, hχ]
  obtain ⟨φ, hφ, hτ⟩ := exists_trace_jacobian_eq fun l hl => (hπ l).trans (by simp [hl])
  obtain ⟨n, hn, h⟩ := exists_mem_derived θ hρ hθ (fun φ => by
    obtain ⟨α, hα⟩ := exists_apply_presentation φ
    exact (hi α).imp fun e he u => Subtype.ext
      ((ContinuousAut.conjugation_eq_iff.1 he _).symm.trans congr((i $(hα u)).1))) hφ
  refine ⟨n, hn, _, ?_, fun N _ W hN hW hN' => homologyTrace_eq_coeff hθ hker W hN hW hN' (α := toHom φ) h φ.2
    fun u => hN' (div_mem_derived θ (Subgroup.commutator_le_left _ _ hφ) u)⟩
  have hJ : (Fox.jacobian θ (toHom φ)).map (Iwasawa.map p χ) = Fox.jacobian (χ.comp θ) (toHom φ) :=
    Matrix.ext fun _ _ => Iwasawa.map_map ..
  rw [map_sub, AddMonoidHom.map_trace, hJ, hτ, hπ]
  simp [-MonoidAlgebra.of_apply, laurentTrace, map_ofNat]
  ring

theorem isAsymmetric (hg : 3 ≤ g) (hρ : Φ.LiesOver ρ) {i : SurfaceGroup p g ≃ₜ* Φ.kernel}
    (hi : Surjective (ContinuousAut.conjugation i)) : Φ.IsAsymmetric ρ := fun m hm => by
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le' hg
  obtain ⟨k, hk⟩ := exists_coeff_laurentTrace_ne (2 * g + 4) m.ne_zero (mt Units.val_eq_one.1 hm)
  have hA : Nat.card (Multiplicative (ZMod (p ^ k))) = p ^ k := by simp
  have := IsProP.of_isPGroup (.of_card hA)
  have := IsProP.of_equiv p i
  obtain ⟨χ, hχ⟩ : ∃ χ : Φ.kernel →ₜ* Multiplicative (ZMod (p ^ k)),
      ∀ l, χ (i (SurfaceGroup.gen p _ l)) = if l = .inl 0 then .ofAdd 1 else 1 :=
    ⟨(SurfaceGroup.lift p (fun l => if l = .inl 0 then .ofAdd 1 else 1) (surfaceRelator_eq_one _)).comp
      (i.symm : Φ.kernel →ₜ* SurfaceGroup p (g + 3)), fun l => by simp⟩
  obtain ⟨n, hn, τ, hτ, htrace⟩ := exists_measure hρ hi χ hχ
  let N := (χ.toMonoidHom.ker.map Φ.kernel.subtype).normalCore
  have hN : IsOpenIn N Φ.kernel :=
    (IsOpenIn.map_subtype (W := χ.toMonoidHom.ker) ((isOpen_discrete {1}).preimage χ.continuous)).normalCore
  have hN' : derived Φ.kernel 1 ≤ N := Subgroup.normal_le_normalCore.2 fun x hx =>
    ⟨⟨x, derived_le Φ.isClosed_kernel 1 hx⟩, Layer.apply_eq_one χ hx, rfl⟩
  let W : OpenNormalSubgroup Φ.kernel := ⟨⟨N.subgroupOf Φ.kernel, hN.isOpen⟩, Subgroup.normal_subgroupOf⟩
  obtain ⟨l, hl⟩ : ∃ l, N.relIndex Φ.kernel = p ^ l := IsProP.exists_index_eq p hN.isOpen
  obtain ⟨j, hj⟩ : ∃ j : ℕ, ∀ r ≤ k + l, (p : ℤ_[p]) ^ r ∣ j - m := ⟨_, fun r hr =>
    (pow_dvd_pow _ hr).trans (dvd_sub_comm.1 (Ideal.mem_span_singleton.1 (appr_spec _ _)))⟩
  have hj' {r} (hr : r ≤ k + l) : j = toZModPow r m.1 := by
    rw [← map_natCast (toZModPow r), ← RingHom.sub_mem_ker_iff, ker_toZModPow, Ideal.mem_span_singleton]
    exact hj r hr
  have hc {r} (hr : r ≤ k + l) : (p ^ r).Coprime j :=
    ((ZMod.isUnit_iff_coprime _ _).1 (hj' hr ▸ m.isUnit.map _)).symm
  obtain ⟨δ, hδ⟩ : ∃ δ, ((Iwasawa.proj p W τ).coeff (δ ^ j)).toZMod ≠ ((Iwasawa.proj p W τ).coeff δ).toZMod := by
    obtain ⟨y, hy⟩ := hk j (hj' (by omega))
    have := W.toSubgroup.quotient_finite_of_isOpen W.isOpen
    contrapose! hy
    rw [← hτ, Iwasawa.eval_map]
    exact toZMod_coeff_eval_pow W χ.toMonoidHom _ (fun x hx =>
      (Subgroup.mem_map_iff_mem Φ.kernel.subtype_injective).1 (Subgroup.normalCore_le _ hx))
      ((hc (r := l) (by omega)).coprime_dvd_left hl.dvd) (hA.symm ▸ hc (by omega)) hy y
  refine ⟨N, j, inferInstance, hN, hN', by simpa [hl] using hj l (by omega), _, δ⁻¹.out.2, n, hn, ?_⟩
  rw [← Subgroup.coe_pow, htrace N W hN rfl hN', htrace N W hN rfl hN', add_sub_add_left_eq_sub, ← mul_sub,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 (hN.relIndex_ne_zero Φ.isClosed_kernel)), ← map_sub,
    QuotientGroup.mk_pow, QuotientGroup.out_eq', ← inv_pow, inv_inv,
    IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p], norm_algebraMap']
  rw [Ne, ← RingHom.sub_mem_ker_iff, ker_toZMod, IsLocalRing.notMem_maximalIdeal] at hδ
  exact PadicInt.isUnit_iff.1 hδ

end MainClauses.AnabelianReciprocity.Tower.Exact.Example
