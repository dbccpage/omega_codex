import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ThetaLift.LeviPushforward
import Gln.ArtinConjecture.AllFields.Chains.CrossCapProduct
noncomputable section
open scoped Classical TensorProduct Pointwise
namespace ArtinAllFields.Zeta.ZetaThetaLift
open Matrix Ch ArtinAllFields.Cx
variable {p n q : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} {S : Set (Pl K)}
  {H : Hyp n R X S} {χ : (Af K)ˣ →* Rˣ} {O : Subgroup (GA K 1)}
  (h : H.Ok χ) (ch : (p : R) = 0) (sm : IsLastVectorLevel X S χ O) {c : Ker n n K R} (hc : X.IsKernel c)
include h ch sm hc

theorem isCocycle_capL : ((lev n X S O).tot (base χ H)).IsCocycle (X.leviSys S H.π χ H.𝓘) Prod.fst forgetL (dimX K n) (leviCap X S χ O c) := 
  have : NeZero n := ⟨h.pos⟩
  ThetaLiftLevi.cocycleL sm h hc

omit ch in
theorem ThetaLiftLevi.htpy_push [NeZero n] (x : Sys.IsCross ((sq n X S).tot H.low) ((one X S O).tot (line X S χ)) ((lev n X S O).tot (base χ H))
    Cross.mid Cross.mid (bx (sc R _))) : Htpy R (-dimX K n) (X.leviAlexanderWhitney₂ S H.π χ H.𝓘 ∘ₗ leviPushforward χ O H c ∘ₗ x.map)
      (TensorProduct.map (((sq n X S).tot H.low).cap H.low forget (dimX K n) (rankNCap X S c)) (push₁ X S χ O)) := by
  obtain ⟨v, A, -⟩ := Side.IsStep.kunneth h
  have N := cocycleN h hc
  obtain ⟨T, k, e⟩ := CrossCap.exists_map N (isMap_average sm).isCocycle x.left x.right X.valid_sys X.valid_sys ((X.even_deg.mul_right n).mul_right n)
  rw [Sys.cap_eq_map] at k
  refine .trans (.of_eq (Cross.ext _ T fun s t a ha b hb => ?_)) (k.cast (by omega))
  rw [e s t a ha b hb, LinearMap.comp_apply, LinearMap.comp_apply, x.map_of ha hb, Shuffle.map_eilenbergZilber₂, Shuffle.map_eilenbergZilber₂]
  refine Shuffle.eilenbergZilber_congr₂ fun r ne _ i j => ?_
  have ha := x.left.sub_anti (t := r.map Prod.fst) (by simpa) (fun v => (i v).1) ha
  have hb := x.right.sub_anti (t := r.map Prod.snd) (by simpa) (fun v => (j v).1) hb
  rw [leviPushforward, (cocycleL sm h hc).cap_of x.valid v (x.sub r ne a ha b hb)]
  simp only [aw, Nat.sub_zero, List.take_length, List.length_map, ← List.map_take, ← List.map_drop]
  obtain l | ⟨-, l⟩ := CapAux.faces (dimX K n) r
  · simp only [l, List.map_nil, Sys.of_nil, map_zero, Shuffle.AlexanderWhitney]
  have le := List.map_subset Prod.fst (r.drop_subset (r.length - (dimX K n + 1)))
  generalize r.drop _ = u at l le ⊢
  generalize r.take _ = f
  have eu : (u.map Cross.mid).map Box.firstComponents = u.map Prod.fst := List.map_map
  have l' := (u.length_map Prod.fst).trans l
  rw [cap_externalProduct sm h hc (by simpa) (eu ▸ x.left.sub_anti (List.ne_nil_of_length_eq_add_one l') le ha) (CorrespondenceFibre₃.mem_sub.1 hb).1, eu]
  refine (A _ _ (N.sub _ _ le l' a ha) _ (av_ps_of_mem_sch sm (CorrespondenceFibre₃.mem_sub.1 hb).1)).trans ?_
  simp only [End.alexanderWhitney_eq_sum₂, List.length_map, ← List.map_take, ← List.map_drop, List.map_map]
  rfl

theorem exists_levi {e F₁} (l : (one X S O).IsLift (R := R) (· * ·) e F₁) : ∃ (F : _) (E : H.low.Ch ⊗[R] (line X S χ).Ch →ₗ[R] (base χ H).Ch),
    (lev n X S O).IsLift (baseAct n K) (dimX K n + e) F ∧ IsHom 0 E ∧ Htpy R e (X.leviAlexanderWhitney₂ S H.π χ H.𝓘 ∘ leviPushforward χ O H c ∘ (lev n X S O).real _ F ∘ E)
      (TensorProduct.map (X.zeta S c 1 H.low) (push₁ X S χ O ∘ₗ (one X S O).real _ F₁)) := by
  have : NeZero n := ⟨h.pos⟩
  have w : H.low.Valid := X.valid_sys
  have v : (ThetaLiftLevi.sq n X S).Valid := ThetaLiftLevi.valid_sq
  have ev : Even (dimX K n : ℤ) := ((X.even_deg.mul_right n).mul_right n).natCast
  obtain ⟨F, lF, eq⟩ := ThetaLiftLevi.exists_sq H.π (ThetaLiftLevi.isStdZ_of_isKernel h hc) (X.isSupp_allow (𝓘 := H.𝓘) h.lev)
  have b := ThetaLiftLevi.isCross_base (H := H) (χ := χ)
  obtain ⟨E, lE, k⟩ := ThetaLiftLevi.exists_prod v (valid_one (X := X) (S := S) (O := O)) b lF l ev (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    fun s f z a m => z a fun G sh => m G (List.forall_mem_map.2 fun j k => sh _ (Cross.mem_rect.1 k).1)
  have P : IsHom _ (X.leviAlexanderWhitney₂ S H.π χ H.𝓘 ∘ₗ leviPushforward χ O H c) :=
    (Side.IsStep.kunneth h).2.2.toIsHom.comp ((ThetaLiftLevi.cocycleL sm h hc).isHom (valid_lev.tot valid_base) End.valid_levi)
  have Q := (ThetaLiftLevi.htpy_push h sm hc (ThetaLiftLevi.isCross v valid_one b)).right (Cross.isHom_map w.isDifferentialGraded₂ b.right.isDifferentialGraded₂ (v.tot w).isDifferentialGraded₂ (valid_one.tot b.right).isDifferentialGraded₂
    (v.isHom_real (𝒮 := H.low.sub []) w (fun _ => rfl) lF) (valid_one.isHom_real (𝒮 := ⊤) b.right (fun _ => rfl) l) ev)
  refine ⟨E, b.map, lE, b.isHom, ?_⟩
  rw [eq, TensorProduct.map_comp]
  exact ((k.left P).cast (by omega)).trans (Q.cast (by omega))

end ArtinAllFields.Zeta.ZetaThetaLift
