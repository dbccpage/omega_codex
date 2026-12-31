import Gln.ArtinConjecture.AllFields.SphereSpectrum.PoincareDuality.TwistedOrbits
import Gln.ArtinConjecture.AllFields.SphereSpectrum.PoincareDuality.SphericalLimit
import Gln.ArtinConjecture.AllFields.SphereSpectrum.PoincareDuality.MeetingSimplices
import Gln.ArtinConjecture.AllFields.SphereSpectrum.PoincareDuality.SchwartzDuality
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Function
open scoped Classical TensorProduct
open ArtinSoluble.Z.K hiding ExactAt cob
namespace ArtinAllFields.SphereSpectrum.PoincareDuality₃
open Ch Ch.Fn MulAction
variable {p : ℕ} [Fact p.Prime] [StableData p] [Stable p] {Γ P Q V J Y 𝒜 : Type} [Group Γ] [Group P] [Group Q] {ι : Γ →* P} {q : P →* Q}
  [MulAction P J] [MulAction P Y] [MulAction Γ Y] [MulAction Γ 𝒜] [TopologicalSpace Y] [ContinuousConstSMul P Y]
  {F : Fam p V fun _ : SingleObj P => Y → ZMod p} {𝔉 : Fib Γ V} {S : Submodule (ZMod p) (Y → ZMod p)} {ℓ : Y → 𝒜} {D : ℕ}

theorem IsCover.top_sph (h : IsCover F 𝔉 ι S) (ex : IsGrpExt ι q) (hι : ∀ γ (y : Y), ι γ • y = γ • y) (ov : PoincareDuality₃.Over 𝔉 ℓ) {fu}
    (fund : 𝔉.IsFund D (toPermHom Γ 𝒜) .univ fu) (hS : ∀ a, a ∈ S ↔ IsLocallyConstant a ∧ (ℓ '' support a).Finite)
    (C : Cover P J Y) (free : ∀ (g : P) (j : J), g • j = j → g = 1) (bdd : ∀ j, (ℓ '' C.Z j).Finite) (cover : ∀ a, ∃ j, ∀ y, ℓ y = a → y ∈ C.Z j)
    (M : List J → List V → Prop) (mono : ∀ {τ τ' σ σ'}, τ ⊆ τ' → σ ⊆ σ' → M τ σ → M τ' σ')
    (inv : ∀ γ τ σ, M (List.map (ι γ • ·) τ) (List.map (𝔉.act γ) σ) → M τ σ) (meet : ∀ τ, IsMeet 𝒜 𝔉 (M τ))
    {b : IsSub ((Act.smul P J).prod F.toAct) fun _ s => ¬ M (s.map Prod.fst) (s.map Prod.snd)} {L : Pic p P} {κ} (sκ : IsSph b L D κ)
    (len : ∀ s, s.length ≠ D + 1 → κ s = 0) (j : J) (det : (∀ σ, ez κ [j] σ ≠ 0 → M [j] σ) → ∀ a : 𝒜, Detects 𝔉 D (stabilizer Γ a) (ez κ [j]))
    {ρ : Γ → (Y → ZMod p) → Y → ZMod p} (hρ : ∀ γ a y, ρ γ a y = a ((ι γ)⁻¹ • y)) {T X : Cx p (SingleObj Q)} {x : Lift X} (e : (𝔉.sys ρ S).Ch ≃+ Sp X)
    (pr : F.SphCo L⁻¹ q.toFunctor x 0 fun _ s a => e (Sys.of _ s a)) {t : Lift T} {ε f}
    (se : Sph (𝟭 _) t (MeanDiagram.const p _ (ZMod p)).lift 0 ε) (qe : ∀ i, IsQuasiIsomorphism (ε i)) (m : IsMap (𝟭 _) T X D f) : Sph (𝟭 _) t x D f := by
  have v := ov.valid
  obtain ⟨ρ, rfl⟩ : ∃ r : Representation (ZMod p) Γ (Y → ZMod p), ρ = fun γ => ⇑(r γ) :=
    ⟨⟨⟨fun γ => ⟨⟨ρ γ, fun _ _ => by ext; simp [hρ]⟩, fun _ _ => by ext; simp [hρ]⟩, by ext; simp [hρ]⟩, fun _ _ => by ext; simp [hρ, mul_smul]⟩, rfl⟩
  have hρ' (γ a y) : ρ γ a y = a (γ⁻¹ • y) := by rw [← hι, map_inv]; exact hρ γ a y
  have st (γ a) (m : a ∈ S) : ρ γ a ∈ S := by
    rw [funext (hρ' γ a)]; rw [hS] at m ⊢
    exact ⟨m.1.comp_continuous (ov.cont _), (m.2.image (γ • ·)).subset (Set.forall_mem_image.2 fun y n => ⟨_, ⟨_, n, rfl⟩, by simp [ov.ℓ_smul]⟩)⟩
  have fin (j τ σ a) (m : a ∈ S) : {γ | M (List.map (ι γ • ·) τ) σ ∧ ∃ y ∈ C.Z j, a (ι γ • y) ≠ 0}.Finite := by
    refine ((bdd j).biUnion fun r _ => ((hS a).1 m).2.biUnion fun r' _ => ((meet τ).fin v σ r' r).inv).subset ?_
    rintro γ ⟨k, y, z, n⟩
    exact Set.mem_biUnion ⟨y, z, rfl⟩ (Set.mem_biUnion ⟨_, n, rfl⟩ ⟨inv γ _ _ (by rwa [mv_inv v]), by simp [hι, ov.ℓ_smul]⟩)
  have supp (s) (n : κ s ≠ 0) : M (s.map Prod.fst) (s.map Prod.snd) := by_contra fun k => n <| by
    simpa using sκ.sph.null (SingleObj.star P) s (not_imp_comm.1 (len s) n) 1 (by simp) (mem_when.2 (.inl k))
  have supp' (τ σ) (n : ez κ τ σ ≠ 0) : M τ σ := let ⟨r, _, a, b, c⟩ := exists_of_eilenbergZilber_ne_zero n; mono a b (supp r c)
  have eqv (γ τ σ) : ez κ (List.map (ι γ • ·) τ) (List.map (𝔉.act γ) σ) = ez κ τ σ := by
    rw [eilenbergZilber_list_map, ← h.act]; congr 1; ext s
    by_cases l : s.length = D + 1
    exacts [mul_left_cancel₀ one_ne_zero (sκ.sph.nat (arr (ι γ)) s l 1 (by simp)), by simp [len, l]]
  have cl : cob κ = fun _ => 0 := funext fun s => by
    by_cases l : s.length = D + 2
    exacts [by simpa using sκ.sph.closed (SingleObj.star P) s l 1 (by simp), cob_eq_zero fun t _ _ => len t (by omega)]
  let _ : MulAction Γ J := .compHom J ι
  have hyp : Hyp 𝔉 D ℓ C.Z fun τ σ => sg p τ.length * ez κ τ σ := by
    refine ⟨ov, fun γ j y m => hι γ y ▸ C.smul _ j y m, cover, fun γ j k => ex.inj ((free _ j k).trans ι.map_one.symm),
      fun γ τ σ => congrArg₂ _ (by simp) (eqv γ τ σ), fun τ σ n => ⟨by rintro rfl; simp at n, ?_⟩, fun τ σ => ?_,
      fun τ => (meet τ).thin v fun σ n => supp' _ _ (right_ne_zero_of_mul n), fun a => ⟨j, by simpa [sg] using det (supp' _) a⟩⟩
    · obtain ⟨r, l, -, -, c⟩ := exists_of_eilenbergZilber_ne_zero (right_ne_zero_of_mul n)
      exact and_assoc.1 ⟨(meet τ).cell σ (supp' _ _ (right_ne_zero_of_mul n)), by have := not_imp_comm.1 (len r) c; omega⟩
    · obtain _ | ⟨i, τ⟩ := τ
      · simp
      have := eilenbergZilber_coboundary₃ (len [] (by simp)) (i :: τ) σ
      rw [cl, Shuffle.eilenbergZilber_zero, eq_comm, sub_eq_zero] at this
      rw [cob_congr (c' := fun t => sg p τ.length * ez κ t σ) (by simp +contextual), cob_mul, cob_mul, this]
      simp [sg]; ring
  obtain ⟨W, ⟨β⟩⟩ : ∃ W, Nonempty ((simplex p P J).cx.Tens (X.comap (SimplexObject.to J _ q)) W) := ⟨_, ⟨Cx.tensorTens _ _⟩⟩
  have val := valid_sys v st
  obtain ⟨c, sc, hc⟩ := h.exists_collapse ex (fun a m => ((hS a).1 m).1) C sκ (fun s z k => ((meet _).cell _ k).2 z)
    (fun j s a m => by simpa [comp_def] using fin j (s.map Prod.fst) (s.map Prod.snd) a m) hρ val ov.ok len e pr β
  obtain ⟨Θ, hΘ, cur⟩ := exists_toCech_and_cur β sc.isMap.1
  obtain ⟨fr, hfr⟩ := exists_frame (one_smul P) mul_smul free
  have mem {s a} (m : a ∈ (𝔉.sys (fun γ => ρ γ) S).sub s) := (h.sub (SingleObj.star P) s a).2 (mem_sub.1 m).1
  have de : ∀ z, d (e z) = e (d z) := Sys.Ch.ind' (by simp)
    (fun s n a m => by rw [val.d_of m, map_cob]; exact pr.mapCo.closed _ s n a (mem m)) (by simp +contextual)
  have pe (n) : ∀ z, e (val.isDifferentialGraded₂.part n z) = (X.isDG _).part n (e z) := Sys.Ch.ind' (by simp) (fun s k a m => by
    rw [val.isDifferentialGraded₂.part_apply _ (Sys.of_mem (n := s.length - 1 + 0) (by simp)), (X.isDG (SingleObj.star Q)).part_apply _ (pr.mapCo.deg _ s k a (mem m)), apply_ite e, map_zero])
    (by simp +contextual)
  refine IsLimit.sph (fun n => e.surjective.forall.2 fun z mz dz g mg k => ?_) hΘ ex.surj (simplex_free fr hfr) cur sc se qe m
  refine (hyp.exact hρ' hS st fund (fun τ y => .mk' (fun z => Θ (e z) τ y) (by simp)) (fun τ y o σ a m => ?_) (x := z)
    (e.injective ((pe n z).trans (IsDifferentialGraded.part_self _ mz)) ▸ val.isDifferentialGraded₂.part_mem n z) (by simpa [de] using dz) (f := g)
    ⟨mg.1, mg.2.1, fun γ τ y => hι γ y ▸ mg.2.2 _ ((ker_iff ex _).2 ⟨γ, rfl⟩) τ y⟩ k).elim ?_
  · obtain _ | ⟨i, τ⟩ := τ
    · simp [hΘ.nil]
    by_cases n : σ = []
    · simp [n]
    refine (cur ⟨i :: τ, by simp⟩ _ (List.Subset.refl _) y o _).symm.trans ((hc ⟨i :: τ, by simp⟩ y o σ n a m).trans ((ez_finsum_comm (fin i (i :: τ) σ a m) fun γ r s t n =>
      ⟨mono (List.map_subset _ s) t (by simpa [comp_def] using supp _ (left_ne_zero_of_mul n)), y, o i (by simp), right_ne_zero_of_mul (right_ne_zero_of_mul n)⟩).trans
      (finsum_eq_of_bijective _ inv_bijective fun γ => ?_)))
    refine (Shuffle.map_eilenbergZilber₂ (AddMonoidHom.mulRight (_ : ZMod p)) _ _ _).symm.trans ?_
    rw [← eilenbergZilber_list_map, ← eqv γ (i :: τ), mv_inv v]
    simp [hι]; ring
  · rintro w ⟨mw, g, hg, rfl, r⟩
    refine ⟨e w, by rw [← val.isDifferentialGraded₂.part_self mw, pe]; exact IsDifferentialGraded.part_mem .., g, ⟨hg.nil, hg.lc, fun π z τ y => ?_⟩, de w, r⟩
    obtain ⟨γ, rfl⟩ := (ker_iff ex _).1 z
    exact (hι γ y).symm ▸ hg.inv γ τ y

end ArtinAllFields.SphereSpectrum.PoincareDuality₃
