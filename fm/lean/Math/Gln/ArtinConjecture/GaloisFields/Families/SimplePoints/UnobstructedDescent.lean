import Gln.ArtinConjecture.GaloisFields.Families.SimplePoints.GeneralisedEigenvectorOperators
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.UnobstructedDescent
open ArtinGalois.Fam ArtinGaloisProofs.f7_74 ArtinGaloisProofs.UnobstructedNeighbours
open DworkFamily.St (AbsGaloisRat)

variable {B : Base} {D : Datum B} {c : Coef B} {H : Type} {C : Cx D c H} {L L' : Type} [Field L] [Field L']
  [Algebra L L'] {y : bT D c →+* L}

theorem simple_desc (hC : C.FamilyComplexHypotheses) {β : ℕ} (h : C.Simple β (ext' L' y)) : C.Simple β y := by
  obtain ⟨h0, ⟨x', hx', hxn⟩, hs⟩ := h
  refine ⟨fun i hi ⟨x, hx, hn⟩ => h0 i hi ⟨up y x, up_GE hx, up_not_mem_coboundaries hn⟩, ?_, fun f hfG hfB => ?_⟩
  · obtain ⟨π, hπ⟩ := exists_dn (L := L) hxn
    exact ⟨dn y π x', dn_GE π hx', hπ⟩
  let F : DegreeSquareMatrix C y β := LinearMap.toMatrix' f
  have hF : ∀ x, F *ᵥ x = f x := fun x => LinearMap.toMatrix'_mulVec f x
  let f' : Module.End L' (Fin (rankAtPoint (ext' L' y) fun n => C.rk n β) → L') := (MatrixExtendScalars y F).mulVecLin
  have hdn : ∀ (π : L' →ₗ[L] L) x, dn y π (f' x) = f (dn y π x) := fun π x => by
    show dn y π (MatrixExtendScalars y F *ᵥ x) = _
    rw [dn_Mu, hF]
  obtain ⟨m', hm', hm⟩ := hs f'
    (fun x hx => decomp y _ (gs (pointCondition_of hC _) β) fun π =>
      show up y (dn y π (f' x)) ∈ C.GeneralizedEigenvectorsAtPoint (ext' L' y) β from hdn π x ▸ up_GE (hfG _ (dn_GE π hx)))
    (fun x hx => decomp y _ _ fun π =>
      show up y (dn y π (f' x)) ∈ C.Bc (ext' L' y) β from hdn π x ▸ up_mem_coboundaries (hfB _ (dn_mem_coboundaries π hx)))
  obtain ⟨π, hπ⟩ := exists_pi (L := L) (L' := L')
  have hfin : ∀ z ∈ Submodule.span L' (Set.range fun h : H => C.hY (ext' L' y) h β), ∀ a : L',
      MatrixDescendByForm y π (a • z) ∈ Submodule.span L (Set.range fun h : H => C.hY y h β) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨h, rfl⟩ := hz
      intro a
      show MatrixDescendByForm y π (a • MatrixExtendScalars y (C.hY y h β)) ∈ _
      rw [Md_smul_Mu_eq_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨h, rfl⟩)
    | zero => intro a; rw [smul_zero, Md_map_zero]; exact Submodule.zero_mem _
    | add u v _ _ hu hv => intro a; rw [smul_add, Md_map_add]; exact Submodule.add_mem _ (hu a) (hv a)
    | smul b u _ hu => intro a; rw [smul_smul]; exact hu _
  refine ⟨MatrixDescendByForm y π m', by simpa using hfin m' hm' 1, fun x hx => ?_⟩
  have e := dn_mem_coboundaries π (hm _ (up_GE hx))
  rwa [dn_sub, dn_mul_up, hdn, dn_up y π hπ] at e

theorem unobstructed_of_unobstructed_ext (hC : C.FamilyComplexHypotheses) {β : ℕ} (h : C.IsUnobstructed₂ β (ext' L' y)) : C.IsUnobstructed₂ β y := by
  obtain ⟨hS', hI', P', hP1, hP2⟩ := h
  have hS := simple_desc hC hS'
  have hinv : ∀ g, GalK D g → InvAt g y := fun g hg t t' hr =>
    (algebraMap L L').injective (hI' g hg t t' hr)
  have hR := pointCondition_of hC y
  refine ⟨hS, hinv, ?_⟩
  let Wp : Submodule L (FreeAlgebra L (H ⊕ {g : AbsGaloisRat // GalK D g})) :=
    { carrier := {P | ∀ x ∈ C.GeneralizedEigenvectorsAtPoint y (β + 1), ev C y (β + 1) P *ᵥ x ∈ C.Bc y (β + 1)}
      zero_mem' := fun x _ => by rw [map_zero, zero_mulVec]; exact Submodule.zero_mem _
      add_mem' := fun {P Q} hP hQ x hx => by
        rw [map_add, add_mulVec]; exact Submodule.add_mem _ (hP x hx) (hQ x hx)
      smul_mem' := fun a P hP x hx => by
        rw [map_smul, smul_mulVec]; exact Submodule.smul_mem _ a (hP x hx) }
  let W : Submodule L (DegreeSquareMatrix C y β) := Wp.map (ev C y β).toLinearMap
  have hker : ∀ v ∈ C.GeneralizedEigenvectorsAtPoint y β, v ∉ C.Bc y β → ∃ w ∈ W, w *ᵥ v ∉ C.Bc y β := by
    intro v hv hn
    obtain ⟨π, hπ⟩ := exists_dn (L := L) (hP1 _ (up_GE hv) (up_not_mem_coboundaries hn))
    obtain ⟨P, e1, e2⟩ := exists_ev_eq_Md_ev β (β + 1) P' π
    refine ⟨ev C y β P, ⟨P, fun x hx => ?_, rfl⟩, ?_⟩
    · have e := dn_mem_coboundaries π (hP2 _ (up_GE hx))
      rw [dn_mul_up] at e
      rw [e2]
      exact e
    · rw [dn_mul_up] at hπ
      rw [e1]
      exact hπ
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (C.Bc y β)
  let V := gs hR β ⊓ Q
  let b := Module.finBasis L W
  let Φ : V →ₗ[L] Fin (Module.finrank L W) → _ ⧸ C.Bc y β :=
    LinearMap.pi fun l => (C.Bc y β).mkQ.comp ((b l : DegreeSquareMatrix C y β).mulVecLin.comp V.subtype)
  have hΦ : LinearMap.ker Φ = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun v hv => ?_
    by_contra hne
    have hn : (v : Fin (rankAtPoint y fun n => C.rk n β) → L) ∉ C.Bc y β := fun hb =>
      hne (Subtype.ext (Submodule.disjoint_def.1 hQ.disjoint _ hb v.2.2))
    obtain ⟨w, hw, hwn⟩ := hker _ v.2.1 hn
    apply hwn
    let ψ : W →ₗ[L] _ ⧸ C.Bc y β :=
      { toFun := fun u => (C.Bc y β).mkQ ((u : DegreeSquareMatrix C y β) *ᵥ (v : Fin (rankAtPoint y fun n => C.rk n β) → L))
        map_add' := fun u u' => by rw [Submodule.coe_add, add_mulVec, map_add]
        map_smul' := fun a u => by rw [Submodule.coe_smul, smul_mulVec, map_smul]; rfl }
    have hψ : ψ = 0 := b.ext fun l => congrFun hv l
    exact (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.congr_fun hψ ⟨w, hw⟩)
  obtain ⟨G, hG⟩ := LinearMap.exists_leftInverse_of_injective Φ hΦ
  let f : Fin (Module.finrank L W) → Module.End L (Fin (rankAtPoint y fun n => C.rk n β) → L) := fun l =>
    (V.subtype.comp (G.comp (LinearMap.single L (fun _ => _ ⧸ C.Bc y β) l))).comp (C.Bc y β).mkQ
  have hf : ∀ l, ∃ m ∈ Submodule.span L (Set.range fun h : H => C.hY y h β),
      ∀ x ∈ C.GeneralizedEigenvectorsAtPoint y β, m *ᵥ x - f l x ∈ C.Bc y β := by
    intro l
    refine hS.2.2 (f l) (fun x _ => (Subtype.property _ : _ ∈ V).1) fun x hx => ?_
    show ((G (LinearMap.single L (fun _ => _ ⧸ C.Bc y β) l ((C.Bc y β).mkQ x)) : V) : _ → L) ∈ C.Bc y β
    rw [show (C.Bc y β).mkQ x = 0 from (Submodule.Quotient.mk_eq_zero _).2 hx, map_zero, map_zero]
    exact Submodule.zero_mem _
  choose m hm hmx using hf
  choose Pm hPm using fun l => span_ev (hm l)
  choose Pw hPw hPw' using fun l => (b l).2
  refine ⟨∑ l, Pm l * Pw l, ?_, ?_⟩
  · intro x hx hn hbad
    change ev C y β (∑ l, Pm l * Pw l) *ᵥ x ∈ C.Bc y β at hbad
    obtain ⟨u, hu, q, hq, rfl⟩ :=
      Submodule.mem_sup.1 (hQ.sup_eq_top ▸ Submodule.mem_top : x ∈ C.Bc y β ⊔ Q)
    have hqG : q ∈ C.GeneralizedEigenvectorsAtPoint y β := by
      have := (gs hR β).sub_mem hx (show u ∈ gs hR β from mem_genEigen_of_mem_boundaries₂ hR hu)
      rwa [add_sub_cancel_left] at this
    let v : V := ⟨q, hqG, hq⟩
    have hsum : ∑ l, f l ((b l : DegreeSquareMatrix C y β) *ᵥ q) = q := by
      have e : G (∑ l, LinearMap.single L (fun _ => _ ⧸ C.Bc y β) l (Φ v l)) = v := by
        rw [show ∑ l, LinearMap.single L (fun _ => _ ⧸ C.Bc y β) l (Φ v l) = Φ v from Finset.univ_sum_single (Φ v)]
        exact LinearMap.congr_fun hG v
      rw [map_sum] at e
      have e' := congrArg (V.subtype) e
      rw [map_sum] at e'
      exact e'
    have h1 : ∑ l, (ev C y β (Pm l * Pw l) *ᵥ q - f l ((b l : DegreeSquareMatrix C y β) *ᵥ q)) ∈ C.Bc y β := by
      refine Submodule.sum_mem _ fun l _ => ?_
      have e : ev C y β (Pw l) = (b l : DegreeSquareMatrix C y β) := hPw' l
      rw [map_mul, ← mulVec_mulVec, hPm, ← e]
      exact hmx l _ (ge_ev hC hinv β (Pw l) q hqG)
    rw [Finset.sum_sub_distrib, hsum, ← sum_mulVec, ← map_sum] at h1
    have h2 := (nice_ev hR β (∑ l, Pm l * Pw l)).2 u hu
    rw [mulVec_add] at hbad
    have h3 := (C.Bc y β).sub_mem hbad h2
    rw [add_sub_cancel_left] at h3
    have h4 := (C.Bc y β).sub_mem h3 h1
    rw [sub_sub_cancel] at h4
    exact hn ((C.Bc y β).add_mem hu h4)
  · intro x hx
    show ev C y (β + 1) (∑ l, Pm l * Pw l) *ᵥ x ∈ C.Bc y (β + 1)
    rw [map_sum, sum_mulVec]
    refine Submodule.sum_mem _ fun l _ => ?_
    rw [map_mul, ← mulVec_mulVec]
    exact (nice_ev hR (β + 1) (Pm l)).2 _ (hPw l x hx)

end ArtinGaloisProofs.UnobstructedDescent

theorem ArtinGalois.Fam.unobstructedDescends_holds : ArtinGalois.Fam.UnobstructedDescends := by
  unfold ArtinGalois.Fam.UnobstructedDescends
  intro B D c H C hC L L' _ _ ι y h
  letI : Algebra L L' := ι.toAlgebra
  exact ArtinGaloisProofs.UnobstructedDescent.unobstructed_of_unobstructed_ext (L' := L') hC h

end
