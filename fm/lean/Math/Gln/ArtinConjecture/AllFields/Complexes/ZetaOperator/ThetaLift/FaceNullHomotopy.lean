import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ThetaLift.KernelEquivariance
noncomputable section
open scoped Classical TensorProduct Pointwise
namespace ArtinAllFields.Zeta.ZetaThetaLift
open Matrix Ch ArtinAllFields.Cx
variable {p n q : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} {S : Set (Pl K)}
  {H : Hyp n R X S} {χ : (Af K)ˣ →* Rˣ} {O : Subgroup (GA K 1)}
  (h : H.Ok χ) (ch : (p : R) = 0) (sm : IsLastVectorLevel X S χ O) (b : Bool) {c : Ker (n + 1) n K R} (hc : X.IsKernel c)

private theorem ThetaLiftFace.valid_tot {G Γ 𝔾 I J B : Type} [Group G] [Group Γ] [Group 𝔾] [TopologicalSpace 𝔾] [IsTopologicalGroup 𝔾] [AddCommGroup B] [Module R B]
    {C : CorrespondenceFibre₃ G Γ 𝔾 I} {Ψ : Sys R Γ J B} (c : C.Valid) (v : Ψ.Valid) : (C.tot Ψ).Valid := by
  have e₁ (γ) (s : List (I × J)) : (s.map ((C.tot Ψ).act γ)).map Prod.fst = (s.map Prod.fst).map (C.𝔉.act γ.1) := by simp
  have e₂ (γ) (s : List (I × J)) : (s.map ((C.tot Ψ).act γ)).map Prod.snd = (s.map Prod.snd).map (Ψ.act γ.2) := by simp
  refine ⟨fun _ => Prod.ext (c.fib.act_one _) (v.act_one _), fun _ _ _ => Prod.ext (c.fib.act_mul ..) (v.act_mul ..),
    fun γ i e => Prod.ext (c.fib.free _ i.1 (congrArg Prod.fst e)) (v.free _ i.2 (congrArg Prod.snd e)),
    fun γ => ⟨fun _ _ => funext fun _ => (v.lin _).1 _ _, fun _ _ => funext fun _ => (v.lin _).2 _ _⟩,
    fun _ => funext (by simp [v.ρ_one]), fun _ _ _ => funext (by simp [v.ρ_mul, mul_assoc]), fun t s ne le => ?_, fun t s ne le => ?_, fun γ s => ?_, fun γ s => ?_⟩
  · rw [CorrespondenceFibre₃.tot_sub]
    split_ifs with o
    swap; · exact bot_le
    rw [CorrespondenceFibre₃.tot_sub, if_pos (c.fib.admissibleAnti₂ (List.map_subset _ le) o)]
    exact fun φ m => ⟨m.1, fun y => v.sub_anti (by simpa) (List.map_subset _ le) (m.2.1 y), m.2.2⟩
  · rw [CorrespondenceFibre₃.tot_null C Ψ t]
    split_ifs with o
    · exact le_top
    rw [CorrespondenceFibre₃.tot_null, if_neg (mt (c.fib.bd_anti (List.map_subset _ le)) o)]
    exact fun φ m y k => v.null_anti (by simpa) (List.map_subset _ le) (m y k)
  · rw [CorrespondenceFibre₃.tot_sub]
    split_ifs with o
    swap; · rintro _ rfl; rw [show (C.tot Ψ).ρ γ 0 = 0 from funext fun _ => (v.lin _).map_zero]; exact zero_mem _
    rw [CorrespondenceFibre₃.tot_sub, e₁, e₂, if_pos (c.fib.admissibleAct _ _ o)]
    refine fun φ m => ⟨?_, fun y => v.sub_act _ _ _ (m.2.1 _), fun u k y => ?_⟩
    · exact (m.1.precomp ((Homeomorph.mulLeft (C.l γ.1)⁻¹).trans (.mulRight (C.r γ.2))).isClosedEmbedding).comp (Ψ.ρ γ.2) (v.lin _).map_zero
    · rw [CorrespondenceFibre₃.tot_ρ, ← mul_assoc, ← (c.comm γ.2 u k).right_comm, m.2.2 u k]; rfl
  · rw [CorrespondenceFibre₃.tot_null C Ψ (s.map _), e₁, e₂]
    split_ifs with o
    · exact fun _ _ => trivial
    rw [CorrespondenceFibre₃.tot_null, if_neg (mt (c.fib.bd_act _ _) o)]
    exact fun φ m y k => v.null_act _ _ _ (m _ trivial)

private theorem ThetaLiftFace.valid_base : (base χ H).Valid := by
  have v : H.low.Valid := X.valid_sys
  have e (γ f) : (base χ H).ρ γ f = chr X S χ γ.2 • H.low.ρ γ.1 f := rfl
  exact ⟨fun i => Prod.ext (v.act_one i.1) (one_mul i.2), fun a b i => Prod.ext (v.act_mul a.1 b.1 i.1) (mul_assoc a.2 b.2 i.2),
    fun γ i e => Prod.ext (v.free _ i.1 (congrArg Prod.fst e)) (mul_eq_right.1 (congrArg Prod.snd e)),
    fun γ => (chr X S χ γ.2 • (v.lin γ.1).mk').isLinear, fun f => by rw [e, Prod.fst_one, Prod.snd_one, v.ρ_one, map_one, one_smul],
    fun a b f => by rw [e, e, e, Prod.fst_mul, Prod.snd_mul, v.ρ_mul, map_mul, mul_smul, (v.lin _).2], fun _ _ _ _ => le_rfl,
    fun _ _ ne le => v.null_anti (by simpa) (List.map_subset _ le), fun γ _ f m => Submodule.smul_mem _ _ (v.sub_act γ.1 [] f m),
    fun γ s f m => Submodule.smul_mem _ _ (by have := v.null_act γ.1 _ f m; rw [base_null]; rwa [List.map_map] at this ⊢)⟩

private theorem ThetaLiftFace.valid_big : (big n X S O).Valid := by
  refine ⟨Cut.valid_fib, fun γ u m => Eq.symm (Subgroup.mem_centralizer_singleton_iff.1 ((?_ : (big n X S O).V ≤ _) m))⟩
  refine sup_le ?_ ?_ <;> rintro _ ⟨t, -, rfl⟩ <;> rw [Subgroup.mem_centralizer_singleton_iff]
  · have comm (a : GA K 1) : t * a = a * t := Units.ext (Matrix.ext (by simp [Matrix.mul_apply, mul_comm]))
    simp only [big_r, MonoidHom.comp_apply, ← map_mul]
    simp [Prod.mul_def, comm]
  · have := part_commute Sᶜ S disjoint_compl_left t (levi (X.emb γ.1, γ.2))
    open Lc in rwa [part_levi] at this

include h ch sm

theorem ker_mem {φ} (m : φ ∈ schwartzOnQuotient (big n X S O).V (coef S (cong p K n) H.π)) : ker X S χ O φ ∈ schwartzTensor _ (coef S (cong p K _) (X.ind S H.π χ)) :=
  ThetaLiftFace.ker_mem h ch sm m

include hc

theorem isCocycle_faceCap : ((face n X S O b).tot (base χ H)).IsCocycle (X.parSys S b H.π χ H.𝓘) Prod.fst forget (deg K * (n + 1) * n) (faceCap X S χ O c) :=
  ThetaLiftFace.cocycle_face h ch sm hc b

theorem htpy_face : Htpy R (-1 - (deg K * (n + 1) * n : ℕ))
    (inc _ (H.high χ {b}) ∘ inc _ (H.edge χ b) ∘ facePushforward χ O b H c ∘ (big n X S O).toFace (base χ H) (faceFib n K b)) 0 :=
  have v : (big n X S O).Valid := ThetaLiftFace.valid_big
  ThetaLiftFace.htpy h ch sm hc b (ThetaLiftFace.valid_tot v ThetaLiftFace.valid_base) (ThetaLiftFace.valid_tot (ThetaLiftFace.valid_whole v) ThetaLiftFace.valid_base) (ThetaLiftFace.valid_tot ⟨Cut.valid_cut, v.comm⟩ ThetaLiftFace.valid_base)

end ArtinAllFields.Zeta.ZetaThetaLift
