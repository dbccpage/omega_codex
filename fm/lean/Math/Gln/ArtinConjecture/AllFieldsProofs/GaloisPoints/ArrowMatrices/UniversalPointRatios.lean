import Gln.ArtinConjecture.AllFields.GaloisPoints.FreePoints
import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.ArrowMatrices.MatrixModel

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace ArtinAllFieldsProofs.YArrows1
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module ArtinAllFields ArtinAllFields.Gal
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S T : F.Lev}

theorem map_ratio {R R' : Type} [CommRing R] [CommRing R'] (P : GPt F n R) (f : R →+* R') (i l : Fin (n + 1)) :
    (P.map f).ratio i l = f ∘ P.ratio i l := by
  funext g; simp [GPt.ratio]

theorem map_slope {R R' : Type} [CommRing R] [CommRing R'] (P : GPt F n R) (f : R →+* R') (i l : Fin (n + 1)) :
    (P.map f).slope b i l = f ∘ P.slope b i l := by
  funext w
  have hη (a) : (P.map f).η w a = f (P.η w a) := rfl
  simp [GPt.slope, GPt.ratio, hη, map_sum]

theorem ratio_one {A R : Type} [CommRing A] [CommRing R] [Algebra A R] {P : GPt F n R} (h : IsFlagged S A P)
    (i l : Fin (n + 1)) : P.ratio i l 1 = 1 := by
  simp [GPt.ratio, GPt.χ, h.one]

theorem ratio_cont {A R : Type} [CommRing A] [CommRing R] [Algebra A R] {P : GPt F n R} (h : IsFlagged S A P)
    (i l : Fin (n + 1)) : IsCont A (P.ratio i l) :=
  (h.cont_y i i).mul ((h.cont_y l l).comp continuous_inv)

theorem ratio_unr {A R : Type} [CommRing A] [CommRing R] [Algebra A R] {P : GPt F n R} (h : IsFlagged S A P)
    (i l : Fin (n + 1)) {g : F.G} (hg : g ∈ inertiaOff F.G S.set) : P.ratio i l g = 1 := by
  obtain ⟨w, hw, hg'⟩ := hg
  simp [GPt.ratio, GPt.χ, h.unr g ⟨w, hw, hg'⟩, h.unr g⁻¹ ⟨w, hw, inv_mem hg'⟩]

theorem χ_mul_zero {A R : Type} [CommRing A] [CommRing R] [Algebra A R] {P : GPt F n R} (h : IsFlagged S A P)
    (ht : P.t = 0) (g g' : F.G) (i : Fin (n + 1)) : P.χ i (g * g') = P.χ i g * P.χ i g' := by
  have hc : ∀ m, m ≠ i → cst (0 : Fin n → R) i m i = 0 := fun m hm => by
    rw [cst_zero, if_neg]; omega
  simp only [GPt.χ, h.mul, groupMul_y_eq_algebraMul, ht, orderMul_apply]
  rw [Fintype.sum_eq_single i fun m hm => by rw [hc m hm]; ring, cst_left, one_mul]

theorem ratio_mul {A R : Type} [CommRing A] [CommRing R] [Algebra A R] {P : GPt F n R} (h : IsFlagged S A P)
    (ht : P.t = 0) (g g' : F.G) (i l : Fin (n + 1)) : P.ratio i l (g * g') = P.ratio i l g * P.ratio i l g' := by
  simp only [GPt.ratio, mul_inv_rev, χ_mul_zero h ht]
  ring

theorem ratio_mul_sub (i l : Fin (n + 1)) (g g' : F.G) :
    (upt n b S).ratio i l (g * g') - (upt n b S).ratio i l g * (upt n b S).ratio i l g' ∈ I0 n b S := by
  let π := Ideal.Quotient.mk (I0 n b S)
  have hf : IsFlagged S (Y n b S) ((upt n b S).map π) :=
    ((isLocPt_universalPoint n b S).toIsPt.map (.id _) le_rfl π fun _ => rfl).toIsFlagged
  have ht : ((upt n b S).map π).t = 0 :=
    funext fun j => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (.inr ⟨j, rfl⟩))
  have := ratio_mul hf ht g g' i l
  rw [map_ratio] at this
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, _root_.map_mul, sub_eq_zero]
  exact this

theorem pt_t (z : Point (Y n b S)) (h0 : I0 n b S ≤ z.ker) : z.pt.t = 0 :=
  funext fun j => h0 (Ideal.subset_span (.inr ⟨j, rfl⟩))

theorem exists_rep (z : Point (Y n b S)) (h0 : I0 n b S ≤ z.ker) (i l : Fin (n + 1)) :
    ∃ ρ : MatRep F.G Unit z.k, ρ.IsRep (Y n b S) S.set ∧ ∀ g, ρ g () () = z.pt.ratio i l g := by
  have h := z.isPt.toIsFlagged
  refine ⟨{ toFun := fun g => Matrix.of fun _ _ => z.pt.ratio i l g, map_one' := ?_, map_mul' := fun g g' => ?_ },
    ⟨ResFin.p_mem p _, fun _ _ => ratio_cont h i l, fun g hg => ?_⟩, fun _ => rfl⟩
  · ext a c
    rw [Matrix.of_apply, Subsingleton.elim a c, Matrix.one_apply_eq, ratio_one h]
  · ext a c
    simp only [Matrix.of_apply, Matrix.mul_apply, Fintype.sum_unique]
    exact ratio_mul h (pt_t z h0) g g' i l
  · ext a c
    rw [Subsingleton.elim a c, Matrix.one_apply_eq]
    exact ratio_unr h i l hg

theorem openOn_sum_le {R ι : Type} [CommRing R] {I : Ideal R} (s : Finset ι) (c : Point R → ι → ℕ)
    (h : ∀ a ∈ s, ∀ r, OpenOn I fun z => c z a ≤ r) (r : ℕ) : OpenOn I fun z => ∑ a ∈ s, c z a ≤ r := by
  classical
  induction s using Finset.induction generalizing r with
  | empty => exact ⟨⊤, fun z _ => by simpa using Ideal.IsPrime.ne_top (I := z.ker) inferInstance⟩
  | insert a s ha ih =>
    choose J hJ using h a (Finset.mem_insert_self a s)
    choose K hK using ih fun x hx => h x (Finset.mem_insert_of_mem hx)
    refine ⟨⨆ j ∈ Finset.range (r + 1), J j * K (r - j), fun z hz => ?_⟩
    have hJ' : ∀ r, c z a ≤ r ↔ ¬ J r ≤ z.ker := fun r => hJ r z hz
    have hK' : ∀ r, ∑ a ∈ s, c z a ≤ r ↔ ¬ K r ≤ z.ker := fun r => hK r z hz
    show ∑ a ∈ insert a s, c z a ≤ r ↔ _
    rw [iSup₂_le_iff, Finset.sum_insert ha]
    simp only [(inferInstance : z.ker.IsPrime).mul_le, not_forall, not_or, ← hJ', ← hK', Finset.mem_range,
      exists_prop]
    exact ⟨fun e => ⟨c z a, by omega, le_rfl, by omega⟩, fun ⟨j, hj, e1, e2⟩ => by omega⟩

theorem isCont_iff_of_surjective {A B X U : Type} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B] [AddCommGroup X]
    [Module A X] [Module B X] [Algebra A B] [IsScalarTower A B X] [TopologicalSpace U] {h : U → X}
    (hs : Function.Surjective (algebraMap A B)) : IsCont A h ↔ IsCont B h := by
  have : IsLocalHom (algebraMap A B) := .of_surjective _ hs
  refine ⟨fun a => a.extend (IsCont.jacobson_le _), fun ⟨N, fg, m, c⟩ => ⟨N.restrictScalars A, ?_, m, fun k t => ?_⟩⟩
  · exact fg.restrictScalars_of_surjective hs
  · have e : (Ring.jacobson A ^ k).map (algebraMap A B) = Ring.jacobson B ^ k := by
      rw [Ideal.map_pow, ringJacobson_eq_maximalIdeal, ringJacobson_eq_maximalIdeal,
        ← Ideal.map_comap_of_surjective _ hs (maximalIdeal B), maximalIdeal_comap (algebraMap A B)]
    refine (c k t).mono fun u hu => ?_
    rw [← Ideal.smul_restrictScalars, e]
    exact hu

theorem arrows_lower {A B M : Type} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing A]
    [CommRing M] [Algebra A M] [Algebra B M] [Algebra B A] [IsScalarTower B A M]
    (hs : Function.Surjective (algebraMap B A)) (h : S ≤ T) (hT : T.IsDeep) {ℓ ℓ' : F.G → M} {sl sl' : F.Prime → M}
    (eℓ : ℓ' = ℓ) (esl : sl' = sl) (ℓone : ℓ 1 = 1) (ℓmul : ∀ g g', ℓ (g * g') = ℓ g * ℓ g') (hc : IsCont A ℓ)
    (hu : ∀ g ∈ inertiaOff F.G S.set, ℓ g = 1) (hsl : ∀ w : F.Prime, w ∉ S.primes → sl w = 0)
    (side : Bool) (u : F.Prime → F.G → M) : arrows T B ℓ' sl' side u = arrows S A ℓ sl side u := by
  subst eℓ esl
  ext x
  refine ⟨fun ⟨a1, a2, a3, a4, a5, a6⟩ => ⟨a1, (isCont_iff_of_surjective hs).1 a2, ?_, a4, a5, a6⟩,
    fun ⟨a1, a2, a3, a4, a5, a6⟩ => ⟨a1, (isCont_iff_of_surjective hs).2 a2,
      fun g ⟨w, t, i⟩ => a3 g ⟨w, fun e => t (h e), i⟩, a4, a5, a6⟩⟩
  have cx : IsCont A x.1 := (isCont_iff_of_surjective hs).1 a2
  intro g hg
  obtain ⟨w, s, i⟩ := hg
  by_cases t : w ∈ T; swap
  · exact a3 g ⟨w, t, i⟩
  have s' : F.prime w ∉ S.primes := mt Univ.prime_mem.1 s
  have d : Deep (F.prime w) := (hT _ (T.mem_primes.1 (Univ.prime_mem.2 t))).resolve_left (Univ.not_wild s')
  let φ : F.G →* Matrix (Fin 2) (Fin 2) M :=
    { toFun := fun g => !![ℓ' g, x.1 g; 0, 1]
      map_one' := by
        have : x.1 1 = 0 := by simpa [ℓone] using a1 1 1
        simp [ℓone, this, Matrix.one_fin_two]
      map_mul' := fun g g' => by simp [ℓmul, a1, add_comm] }
  have mem (g : F.G) : g ∈ φ.ker ↔ ℓ' g = 1 ∧ x.1 g = 0 := by
    simp [MonoidHom.mem_ker, φ, Matrix.one_fin_two]
  have closed : IsClosed ((φ.ker.map F.G.subtype : Subgroup (𝔾 p)) : Set (𝔾 p)) := by
    refine F.K.isClosed.isClosedMap_subtype_val (φ.ker : Set F.G) ?_
    rw [show (φ.ker : Set F.G) = {g | ℓ' g = 1} ∩ {g | x.1 g = 0} from Set.ext mem]
    exact (hc.isClosed_eq (.const _)).inter cx.isClosed_zero
  have hτ : (F.prime w).place.I ⊓ F.G ≤ φ.ker.map F.G.subtype :=
    d.marked.isTau.I_le (K := F.K) d.1 closed ⟨tau (F.prime w), (mem _).2
      ⟨hu _ ⟨(F.prime w).place, mt S.mem_primes.2 s', (isTau_tau (Univ.not_wild s')).1.1.1⟩,
        by simpa [hsl _ s'] using a4 _ d⟩, rfl⟩
  let m : F.G := ⟨_, F.mover_mem w⟩
  have := hτ (x := F.G.subtype (m * g * m⁻¹))
    (Subgroup.mem_inf.2 ⟨by rw [← F.mover_smul]; exact Place.conj_mem_I_smul.2 i, (m * g * m⁻¹).2⟩)
  rw [Subgroup.mem_map_iff_mem F.G.subtype_injective, φ.normal_ker.mem_comm_iff, inv_mul_cancel_left, mem] at this
  exact this.2

theorem arrowsWith_lower (z : Point (Y n b S)) (h0 : I0 n b S ≤ z.ker) (h : S ≤ T) (hT : T.IsDeep) (i l : Fin (n + 1))
    (u : F.Prime → F.G → z.k) : (z.at h).arrowsWith i l u = z.arrowsWith i l u := by
  letI : Algebra (Y n b T) (Y n b S) := (lower n b h).toAlgebra
  letI : Algebra (Y n b T) z.k := (z.at h).f.toAlgebra
  haveI : IsScalarTower (Y n b T) (Y n b S) z.k := .of_algebraMap_eq fun _ => rfl
  have hf := z.isPt.toIsFlagged
  refine arrows_lower (A := Y n b S) (B := Y n b T) (M := z.k) (lower_surjective h) h hT ?_ ?_ (ratio_one hf i l) (fun g g' => ratio_mul hf (pt_t z h0) g g' i l) (ratio_cont hf i l)
    (fun g hg => ratio_unr hf i l hg) (fun w hw => ?_) _ u
  · exact congrArg (fun P : GPt F n z.k => P.ratio i l) (z.pt_at h)
  · exact congrArg (fun P : GPt F n z.k => P.slope b i l) (z.pt_at h)
  · simp [GPt.slope, z.isPt.η_zero w fun e => hw (S.mem_primes.2 e.2)]

end ArtinAllFieldsProofs.YArrows1
