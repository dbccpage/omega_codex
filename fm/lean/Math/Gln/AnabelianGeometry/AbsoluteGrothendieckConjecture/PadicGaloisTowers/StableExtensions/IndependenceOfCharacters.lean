import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.RankOneLatticeBound.Statement

noncomputable section

namespace AbsoluteGrothendieck.PadicGaloisTowers.InertiaCharacterIndependence

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal

variable {p : ℕ} [Fact p.Prime]

theorem smul_eq_galoisExtendCompletion (σ : padicInertiaSubgroup p) (x : ℂ_[p]) : σ • x = galoisExtendCompletion (σ : padicAbsGaloisGroup p) x := rfl

def inertiaRestrictMonoidHom (M : IntermediateField (completedMaxUnramified p) ℂ_[p]) (σ : padicInertiaSubgroup p) : M →* ℂ_[p] where
  toFun m := σ • (m : ℂ_[p])
  map_one' := by rw [smul_eq_galoisExtendCompletion]; simp
  map_mul' x y := by simp only [smul_eq_galoisExtendCompletion, MulMemClass.coe_mul, map_mul]

theorem inertiaRestrictMonoidHom_apply (M : IntermediateField (completedMaxUnramified p) ℂ_[p]) (σ : padicInertiaSubgroup p) (m : M) :
    inertiaRestrictMonoidHom M σ m = σ • (m : ℂ_[p]) := rfl

theorem smul_repr (M : IntermediateField (completedMaxUnramified p) ℂ_[p]) {r : ℕ}
    (b : Module.Basis (Fin r) (completedMaxUnramified p) M) (σ : padicInertiaSubgroup p) (m : M) :
    σ • (m : ℂ_[p]) = ∑ i, ((b.repr m i : completedMaxUnramified p) : ℂ_[p]) * σ • ((b i : M) : ℂ_[p]) := by
  have e : (m : ℂ_[p]) = ∑ i, ((b.repr m i : completedMaxUnramified p) : ℂ_[p]) * ((b i : M) : ℂ_[p]) := by
    conv_lhs => rw [← b.sum_repr m]
    rw [IntermediateField.coe_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rfl
  rw [e, smul_eq_galoisExtendCompletion, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, ← smul_eq_galoisExtendCompletion, ← smul_eq_galoisExtendCompletion, completedMaxUnramified_fix σ _ (b.repr m i).2]

open Classical in
theorem characterDualFamily_holds (p : ℕ) [Fact p.Prime] : AbsoluteGrothendieck.PadicGaloisTowers.TateBoundOpenSubgroup.independenceOfCharactersDualFamily p := by
  intro M r b V hV v₀ hv₀
  choose! σ hσ using hV
  have hli : LinearIndependent ℂ_[p] (fun v : V => (v : Fin r → ℂ_[p])) := by
    have hmon : LinearIndependent ℂ_[p]
        (fun v : V => ((inertiaRestrictMonoidHom M (σ v) : M →* ℂ_[p]) : M → ℂ_[p])) := by
      refine (linearIndependent_monoidHom M ℂ_[p]).comp (fun v : V => inertiaRestrictMonoidHom M (σ v)) ?_
      intro v w hvw
      apply Subtype.ext
      funext i
      rw [hσ v v.2 i, hσ w w.2 i]
      exact DFunLike.congr_fun hvw (b i)
    rw [Fintype.linearIndependent_iff] at hmon ⊢
    intro g hg
    apply hmon g
    funext m
    have hc : ∀ v : V, inertiaRestrictMonoidHom M (σ v) m =
        ∑ i, ((b.repr m i : completedMaxUnramified p) : ℂ_[p]) * (v : Fin r → ℂ_[p]) i := by
      intro v
      rw [inertiaRestrictMonoidHom_apply, smul_repr M b]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hσ v v.2 i]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hc, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi := congrFun hg i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    calc ∑ v : V, g v * (((b.repr m i : completedMaxUnramified p) : ℂ_[p]) * (v : Fin r → ℂ_[p]) i)
        = ((b.repr m i : completedMaxUnramified p) : ℂ_[p]) * ∑ v : V, g v * (v : Fin r → ℂ_[p]) i := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ => by ring
      _ = 0 := by rw [hi, mul_zero]
  let A : Matrix V (Fin r) ℂ_[p] := fun v => (v : Fin r → ℂ_[p])
  have hrank : A.rank = Fintype.card V := LinearIndependent.rank_matrix (M := A) hli
  have htop : LinearMap.range A.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fintype_fun_eq_card]
    exact hrank
  obtain ⟨l, hl⟩ : (Pi.single (⟨v₀, hv₀⟩ : V) 1 : V → ℂ_[p]) ∈ LinearMap.range A.mulVecLin := by
    rw [htop]; exact Submodule.mem_top
  refine ⟨l, fun v hv => ?_⟩
  have h := congrFun hl ⟨v, hv⟩
  rw [Matrix.mulVecLin_apply] at h
  simp only [Matrix.mulVec, dotProduct, A] at h
  have e1 : ∑ i, l i * v i = ∑ i, v i * l i := Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [e1, h]
  by_cases hvv : v = v₀
  · subst hvv; simp
  · rw [if_neg hvv, Pi.single_eq_of_ne]
    intro h'
    exact hvv (congrArg Subtype.val h')

end AbsoluteGrothendieck.PadicGaloisTowers.InertiaCharacterIndependence
