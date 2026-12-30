import Gln.ArtinConjecture.AllFields.EveryField.Companions.GlobalTwistDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.RetractionZeroLocus
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂ ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing ArtinAllFields.EF.MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open ArtinAllFields.EF.An (HolOn IsPt)
open ArtinAllFields.EF.LocalAtP (OfType IsOrd V2)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {t : Bool} {C : CompleteFieldOverPadicComplex p} {m : Emb p u.K → ℤ} {R ν : Type} [CommRing R] [IsCNL R] [PComplete p R] [Fintype ν] [DecidableEq ν] {X S T : F.Lev} {j : CompletedUnramifiedIntegers p u.K →+* R}
open scoped ArtinAllFields.EF.An
variable {x : MatRep F.G ν R} {A : Type} [CommRing A] {f : Iwasawa (𝕆 R) 𝒯.G →+* A} {c : Half u × ν → Form u.K.fixingSubgroup ν A}

theorem half_map_inj {A k ι σ : Type} [CommRing A] [IsLocalRing A] [Field k] [Fintype ι] [DecidableEq ι] (W : σ → ι → A)
    (h : ∀ v : ι → A, (∀ s, W s ⬝ᵥ v ∈ nonunits A) → ∀ i, v i ∈ nonunits A) (a : A →+* k) (v : ι → k)
    (hv : ∀ s, (a ∘ W s) ⬝ᵥ v = 0) : v = 0 := by
  let π : A →+* ResidueField A := IsLocalRing.residue A
  have nu : ∀ y : A, y ∈ nonunits A ↔ π y = 0 := fun y =>
    ((IsLocalRing.residue_eq_zero_iff y).trans (IsLocalRing.mem_maximalIdeal y)).symm
  have top : Submodule.span (ResidueField A) (Set.range fun s => π ∘ W s) = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφ0, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    choose w hw using fun i => IsLocalRing.residue_surjective (R := A) (φ (Pi.single i 1))
    have expand : ∀ y : ι → ResidueField A, φ y = ∑ i, y i * φ (Pi.single i 1) := fun y => by
      conv_lhs => rw [pi_eq_sum_univ' y]
      simp [map_sum]
    have hwz : ∀ i, w i ∈ nonunits A := h w fun s => (nu _).2 <| by
      have := hφ (Submodule.subset_span ⟨s, rfl⟩)
      rw [LinearMap.mem_ker, expand] at this
      rw [dotProduct, map_sum]
      simpa [π, map_mul, hw] using this
    refine hφ0 (LinearMap.ext fun y => ?_)
    rw [expand]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← hw i]
    simp [π, (nu _).1 (hwz i)]
  have lift : ∀ y : ι → ResidueField A, ∃ u ∈ Submodule.span A (Set.range W), π ∘ u = y := fun y => by
    have hy : y ∈ Submodule.span (ResidueField A) (Set.range fun s => π ∘ W s) := top ▸ Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨s, rfl⟩ := hy; exact ⟨W s, Submodule.subset_span ⟨s, rfl⟩, rfl⟩
    | zero => exact ⟨0, zero_mem _, funext fun i => map_zero π⟩
    | add y z _ _ ihy ihz =>
      obtain ⟨u, hu, rfl⟩ := ihy
      obtain ⟨u', hu', rfl⟩ := ihz
      exact ⟨u + u', add_mem hu hu', funext fun i => map_add π _ _⟩
    | smul r y _ ih =>
      obtain ⟨u, hu, rfl⟩ := ih
      obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective r
      exact ⟨r • u, Submodule.smul_mem _ r hu, funext fun i => map_mul π _ _⟩
  choose U hU hUπ using fun j => lift (Pi.single j 1)
  have hdet : IsUnit (Matrix.det (Matrix.of U)) := by
    refine (IsLocalRing.residue_ne_zero_iff_isUnit _).1 ?_
    have e : (Matrix.of U).map π = 1 := by
      ext i j
      have := congrFun (hUπ i) j
      simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using this
    have := π.map_det (Matrix.of U)
    rw [RingHom.mapMatrix_apply, e, Matrix.det_one] at this
    rw [show IsLocalRing.residue A _ = _ from this]
    exact one_ne_zero
  have kill : ∀ u ∈ Submodule.span A (Set.range W), (a ∘ u) ⬝ᵥ v = 0 := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu => obtain ⟨s, rfl⟩ := hu; exact hv s
    | zero => simp [dotProduct]
    | add u u' _ _ ih ih' =>
      simp only [dotProduct, Function.comp_apply] at ih ih' ⊢
      simp [map_add, add_mul, Finset.sum_add_distrib, ih, ih']
    | smul r u _ ih =>
      simp only [dotProduct, Function.comp_apply] at ih ⊢
      simp [map_mul, mul_assoc, ← Finset.mul_sum, ih]
  have e0 : ((Matrix.of U).map a) *ᵥ v = 0 := funext fun i => kill (U i) (hU i)
  refine Matrix.eq_zero_of_mulVec_eq_zero ?_ e0
  have := a.map_det (Matrix.of U)
  rw [RingHom.mapMatrix_apply] at this
  rw [← this]
  exact (hdet.map a).ne_zero

theorem half_map_val {G ι A k : Type} [CommRing A] [CommRing k] (a : A →+* k) (c : Form G ι A) (z : G → ι → k) :
    (c.map a).val z = c.sum fun s r => a r * z s.1 s.2 := by
  simp only [Form.val, Form.map]
  exact Finsupp.sum_mapRange_index fun s => zero_mul _

theorem half_map_cond {G ι σ Λ A k : Type} [Group G] [TopologicalSpace G] [CommRing Λ] [CommRing A] [CommRing k]
    [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] {f : Λ →+* A} {r : MatRep G ι Λ} {c : σ → Form G ι A}
    (h : IsCond f r c) (a : A →+* k) : IsCond (a.comp f) r fun i => (c i).map a := by
  refine ⟨fun i v => ?_, ?_⟩
  · have e : ∀ g : G, ∀ l, ((r g).map (a.comp f) *ᵥ v - v) l =
        ∑ j, v j * a (((r g).map f *ᵥ (Pi.single j 1 : ι → A) - (Pi.single j 1 : ι → A)) l) := by
      intro g l
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_sub, Finset.sum_sub_distrib, mul_comm]
    have z : ∀ j, ((c i).sum fun s b => a b * a (((r s.1).map f *ᵥ (Pi.single j 1 : ι → A) - (Pi.single j 1 : ι → A)) s.2)) = 0 := fun j => by
      have := congrArg a (h.cycle i (Pi.single j 1))
      simpa [Form.val, Finsupp.sum, map_sum, map_mul] using this
    rw [half_map_val]
    simp only [Finsupp.sum] at z ⊢
    simp only [e, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [mul_left_comm _ (v j), ← Finset.mul_sum]
    rw [z j, mul_zero]
  · obtain ⟨z, hz⟩ := h.indep
    refine ⟨z, ?_⟩
    have e : (Matrix.of fun i l => ((c i).map a).on (a.comp f) r (z l)) =
        (Matrix.of fun i l => (c i).on f r (z l)).map a := by
      ext i l
      simp only [Matrix.of_apply, Matrix.map_apply, Form.on]
      rw [half_map_val]
      simp [Form.val, Finsupp.sum, map_sum, map_mul]
    rw [e, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact hz.map a

theorem half_map_regular {G ι Λ A k : Type} [Group G] [TopologicalSpace G] [CommRing Λ] [CommRing A] [IsLocalRing A] [Field k]
    [Fintype ι] [DecidableEq ι] {f : Λ →+* A} {r : MatRep G ι Λ} {ε : G → Λ}
    (h : Regular f r ε) (a : A →+* k) : Regular (a.comp f) r ε := by
  have nk : ∀ y : k, y ∈ nonunits k ↔ y = 0 := fun y => by simp [mem_nonunits_iff, isUnit_iff_ne_zero]
  refine ⟨fun v hv i => (nk _).2 ?_, fun v hv i => (nk _).2 ?_⟩
  · refine congrFun (half_map_inj (fun (s : G × ι) l => (r s.1).map f s.2 l - (1 : Matrix ι ι A) s.2 l)
      (fun w hw => h.zero w fun g l => ?_) a v fun s => ?_) i
    · simpa [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, Matrix.one_apply] using hw (g, l)
    · have := (nk _).1 (hv s.1 s.2)
      simpa [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, Matrix.one_apply, apply_ite a] using this
  · refine congrFun (half_map_inj (fun (s : G × ι) l => (r s.1).map f l s.2 - f (ε s.1) * (1 : Matrix ι ι A) l s.2)
      (fun w hw => h.two w fun g l => ?_) a v fun s => ?_) i
    · simpa [Matrix.vecMul, dotProduct, sub_mul, mul_sub, Finset.sum_sub_distrib, Matrix.one_apply, mul_comm] using hw (g, l)
    · have := (nk _).1 (hv s.1 s.2)
      simpa [Matrix.vecMul, dotProduct, sub_mul, mul_sub, Finset.sum_sub_distrib, Matrix.one_apply, apply_ite a, mul_comm] using this

theorem half_map {A k : Type} [CommRing A] [IsLocalRing A] [Field k] {f : Iwasawa (𝕆 R) 𝒯.G →+* A} {c : Half u × ν → Form u.K.fixingSubgroup ν A}
    (h : IsHalf x f c) (a : A →+* k) : IsHalf x (a.comp f) fun i => (c i).map a := by
  refine ⟨half_map_regular h.reg a, half_map_cond h.cond a, ?_⟩
  obtain ⟨γ, hd, hu⟩ := h.moves
  refine ⟨γ, hd, fun n hn => ?_⟩
  simpa only [map_sub, map_pow, map_one, RingHom.comp_apply] using (hu n hn).map a
end ArtinAllFieldsProofs.RetractionZeroLocus
