import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.Linking.Statements
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.Linking.TrivialSolution
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.DerivationCorrespondence.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TwoBlockLinking
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinSoluble ArtinSoluble.CA Filter IsLocalRing Ideal.Quotient
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n : ℕ}

omit [IsScal p O] in
theorem inS_mem_targetIdeal (C : Cut n) (S : D.K.Lev) (X : Finset D.K.Prime) {x : 𝒰 O D.K n} (hx : x ∈ sols O n S) :
    inS O D x ∈ tgtIdeal O D C S X :=
  Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (Ideal.mem_sup_left hx))

end ArtinAllFieldsProofs.TwoBlockLinking

namespace ArtinAllFieldsProofs.TwoBlockLinking
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinSoluble ArtinSoluble.CA Filter IsLocalRing Ideal.Quotient
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n : ℕ}

theorem tgt_le_ker (C : Cut n) (S : D.K.Lev) (X : Finset D.K.Prime) (𝔭 : Ideal (𝒰 O D.K n))
    (hle : sols O n S ⊔ tIdeal O D n {C.edge} ≤ 𝔭) : tgtIdeal O D C S X ≤ RingHom.ker ((mkₐ O 𝔭).comp (triv O D)) := by
  refine sup_le (Ideal.map_le_iff_le_comap.2 fun x hx => ?_) (Ideal.map_le_iff_le_comap.2 fun r hr => ?_)
  · rw [Ideal.mem_comap, RingHom.mem_ker, mk_triv_inS, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact hle hx
  · rw [Ideal.mem_comap, RingHom.mem_ker, AlgHom.comp_apply, triv_inQ_of_mem_twists hr, map_zero]


theorem local_alg (𝔭 : Ideal (𝒰 O D.K n)) [h : 𝔭.IsPrime] : IsLocalHom (algebraMap O (𝒰 O D.K n ⧸ 𝔭)) := by
  have := Summands₂.mk_local (O := O) (D := D) h.ne_top
  refine ⟨fun a ha => ?_⟩
  have e : algebraMap O (𝒰 O D.K n ⧸ 𝔭) a = mkₐ O 𝔭 (algebraMap O _ a) := ((mkₐ O 𝔭).commutes a).symm
  rw [e] at ha
  have h3 := (isUnit_of_map_unit (mkₐ O 𝔭) _ ha).map (Ser.const O)
  rwa [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] at h3

theorem exists_src_tan (C : Cut n) (S : D.K.Lev) (X : Finset D.K.Prime) [IsCNL (Tgt O D n ⧸ tgtIdeal O D C S X)]
    (𝔭 : Ideal (𝒰 O D.K n)) [h𝔭 : 𝔭.IsPrime] [IsCNL (𝒰 O D.K n ⧸ 𝔭)] (hle : sols O n S ⊔ tIdeal O D n {C.edge} ≤ 𝔭)
    (d₁ : 𝒰 O D.K C.k →ₗ[O] 𝒰 O D.K n ⧸ 𝔭)
    (hd₁ : d₁ ∈ Tan ((mkₐ O 𝔭).comp (C.constituentSubMap O _)) (sols O C.k S ∪ Set.range (toLoc O D.K C.k)))
    (d₂ : 𝒰 O D.K C.k' →ₗ[O] 𝒰 O D.K n ⧸ 𝔭)
    (hd₂ : d₂ ∈ Tan ((mkₐ O 𝔭).comp (C.other O _)) (sols O C.k' S ∪ Set.range (toLoc O D.K C.k'))) :
    ∃ d ∈ Tan (((mkₐ O 𝔭).comp (triv O D)).comp (Φ O D C)) (srcIdeal O D C S),
      (∀ r, d (inA O D C r) = d₁ r) ∧ (∀ r, d (inB O D C r) = d₂ r) ∧ ∀ x, d (inL O D C x) = 0 := by
  have := Summands₂.mk_local (O := O) (D := D) h𝔭.ne_top
  have := local_triv (O := O) (D := D) 𝔭
  have hF : IsLocalHom (((mkₐ O 𝔭).comp (triv O D)).comp (Φ O D C)) := Rep.local_comp _ _
  have := local_alg (O := O) (D := D) 𝔭
  have : AnalyticLocalRing O (𝒰 O D.K n ⧸ 𝔭) := AnalyticLocalRing.of_isCNL
  obtain ⟨d, hd, hdX⟩ := Ser.exists_tan (((mkₐ O 𝔭).comp (triv O D)).comp (Φ O D C))
    (Sum.elim 0 (Sum.elim (fun a => d₁ (Ser.X O a)) fun a => d₂ (Ser.X O a)))
  have eA : (((mkₐ O 𝔭).comp (triv O D)).comp (Φ O D C)).comp (inA O D C) = (mkₐ O 𝔭).comp (C.constituentSubMap O D.K) :=
    AlgHom.ext fun x => by simp
  have eB : (((mkₐ O 𝔭).comp (triv O D)).comp (Φ O D C)).comp (inB O D C) = (mkₐ O 𝔭).comp (C.other O D.K) :=
    AlgHom.ext fun x => by simp
  have hA : ∀ r, d (inA O D C r) = d₁ r := by
    have : IsLocalHom ((mkₐ O 𝔭).comp (C.constituentSubMap O D.K)) := Rep.local_comp _ _
    have h1 : d ∘ₗ (inA O D C).toLinearMap ∈ Tan ((mkₐ O 𝔭).comp (C.constituentSubMap O D.K)) ∅ := eA ▸ SerAux.tan_comp hd _
    have := Ser.tan_ext _ h1 hd₁ fun a => by simp [inA_X, hdX]
    exact fun r => LinearMap.congr_fun this r
  have hB : ∀ r, d (inB O D C r) = d₂ r := by
    have : IsLocalHom ((mkₐ O 𝔭).comp (C.other O D.K)) := Rep.local_comp _ _
    have h1 : d ∘ₗ (inB O D C).toLinearMap ∈ Tan ((mkₐ O 𝔭).comp (C.other O D.K)) ∅ := eB ▸ SerAux.tan_comp hd _
    have := Ser.tan_ext _ h1 hd₂ fun a => by simp [inB_X, hdX]
    exact fun r => LinearMap.congr_fun this r
  have hL : ∀ x, d (inL O D C x) = 0 := by
    have : IsLocalHom ((((mkₐ O 𝔭).comp (triv O D)).comp (Φ O D C)).comp (inL O D C)) := Rep.local_comp _ _
    have h1 := SerAux.tan_comp hd (inL O D C)
    have := Ser.tan_ext (s' := ∅) _ h1 (Submodule.zero_mem _) fun a => by simp [inL_X, hdX]
    exact fun x => LinearMap.congr_fun this x
  have hFk : ∀ x ∈ srcIdeal O D C S, (((mkₐ O 𝔭).comp (triv O D)).comp (Φ O D C)) x = 0 := fun x hx =>
    RingHom.mem_ker.1 (tgt_le_ker C S X 𝔭 hle (src_le C S X hx))
  let K : Ideal (Src O D C) :=
    { carrier := {x | x ∈ srcIdeal O D C S ∧ d x = 0}
      add_mem' := fun {a b} ha hb => ⟨add_mem ha.1 hb.1, by rw [map_add, ha.2, hb.2, add_zero]⟩
      zero_mem' := ⟨zero_mem _, map_zero d⟩
      smul_mem' := fun c {x} hx => ⟨Ideal.mul_mem_left _ c hx.1, by
        rw [smul_eq_mul, hd.1, hx.2, hFk x hx.1, mul_zero, zero_mul, add_zero]⟩ }
  have m1 : (locIdeal O D C).map (inL O D C) ≤ srcIdeal O D C S := le_sup_left.trans (le_sup_left.trans (le_sup_left.trans le_sup_left))
  have m2 : (sols O C.k S).map (inA O D C) ≤ srcIdeal O D C S := le_sup_right.trans (le_sup_left.trans (le_sup_left.trans le_sup_left))
  have m3 : (sols O C.k' S).map (inB O D C) ≤ srcIdeal O D C S := le_sup_right.trans (le_sup_left.trans le_sup_left)
  have m4 : Ideal.span (Set.range fun a : LCo D.K C.k =>
      inA O D C (toLoc O D.K C.k (Ser.X O a)) - inL O D C (((uL O D.K n).sub C.c C.k).hom O (Ser.X O a))) ≤ srcIdeal O D C S :=
    le_sup_right.trans le_sup_left
  have m5 : Ideal.span (Set.range fun a : LCo D.K C.k' => inB O D C (toLoc O D.K C.k' (Ser.X O a)) -
      inL O D C (({ (uL O D.K n).sub C.c' C.k' with w := 0 } : Loc D.K C.k' _).hom O (Ser.X O a))) ≤ srcIdeal O D C S :=
    le_sup_right
  have hK : srcIdeal O D C S ≤ K := by
    refine sup_le (sup_le (sup_le (sup_le ?_ ?_) ?_) ?_) ?_
    · exact Ideal.map_le_iff_le_comap.2 fun y hy => ⟨m1 (Ideal.mem_map_of_mem _ hy), hL y⟩
    · exact Ideal.map_le_iff_le_comap.2 fun y hy => ⟨m2 (Ideal.mem_map_of_mem _ hy), by rw [hA]; exact hd₁.2 y (Or.inl hy)⟩
    · exact Ideal.map_le_iff_le_comap.2 fun y hy => ⟨m3 (Ideal.mem_map_of_mem _ hy), by rw [hB]; exact hd₂.2 y (Or.inl hy)⟩
    · refine Ideal.span_le.2 ?_
      rintro _ ⟨a, rfl⟩
      exact ⟨m4 (Ideal.subset_span ⟨a, rfl⟩), by rw [map_sub, hA, hL, sub_zero]; exact hd₁.2 _ (Or.inr ⟨_, rfl⟩)⟩
    · refine Ideal.span_le.2 ?_
      rintro _ ⟨a, rfl⟩
      exact ⟨m5 (Ideal.subset_span ⟨a, rfl⟩), by rw [map_sub, hB, hL, sub_zero]; exact hd₂.2 _ (Or.inr ⟨_, rfl⟩)⟩
  exact ⟨d, ⟨hd.1, fun x hx => (hK hx).2⟩, hA, hB, hL⟩

end ArtinAllFieldsProofs.TwoBlockLinking
