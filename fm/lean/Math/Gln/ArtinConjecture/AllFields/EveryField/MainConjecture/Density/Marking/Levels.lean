import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Marking.Tame
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFields.EF.MC.ParallelDensity.MarkingLevels
open ArtinSoluble ArtinSoluble.CA IsLocalRing Filter
variable {p : ℕ} [Fact p.Prime]

theorem eventually_D_le {K : LimitField p} (hK : IsFixedField (K : Subgroup (𝔾 p))) {v : ℕ → QPlace}
    (h : (Place.ofSeq p v).D ≤ K) : ∀ᶠ m in NatHyperfilter, (Place.ofQ p (v m)).D ≤ K := by
  classical
  let N : OpenSubgroup GQ := ⟨(K : Subgroup (𝔾 p)).comap (ofAbsGaloisRat p), FixedSeq.isOpen_comap hK⟩
  have memN : ∀ x : GQ, x ∈ N ↔ ofAbsGaloisRat p x ∈ K := fun x => Iff.rfl
  have key : ∀ᶠ m in NatHyperfilter, (v m).D ≤ N.toSubgroup := by
    by_contra hc
    rw [← Ultrafilter.eventually_not] at hc
    have hex : ∀ᶠ m in NatHyperfilter, ∃ x ∈ (v m).D, x ∉ N := hc.mono fun m hm => by
      simpa [SetLike.le_def] using hm
    let s : ℕ → GQ := fun m => if h : ∃ x ∈ (v m).D, x ∉ N then h.choose else 1
    have hs : ∀ᶠ m in NatHyperfilter, s m ∈ (v m).D ∧ s m ∉ N := hex.mono fun m hm => by
      simp only [s, dif_pos hm]; exact hm.choose_spec
    have h1 : ofSeq p s ∈ (Place.ofSeq p v).D := by
      rw [Place.D_ofSeq]; exact Cheb.mem_limSub (hs.mono fun m hm => hm.1)
    have h2 : ofAbsGaloisRat p (toAbsoluteGalois p (ofSeq p s)) ∈ K := (FixedSeq.ofAbsGaloisRat_mem hK).2 (h h1)
    have h3 : ∀ᶠ m in NatHyperfilter, s m ∈ N := (Z.toGQ_ofSeq_mem_iff_eventually N s).1 h2
    obtain ⟨m, hm1, hm2⟩ := (hs.and h3).exists
    exact hm1.2 hm2
  refine key.mono fun m hm g hg => ?_
  have h1 : toAbsoluteGalois p g ∈ (v m).D := (Place.bijOn_ofQ (p := p) (v m)).1.mapsTo hg
  exact (FixedSeq.ofAbsGaloisRat_mem hK).1 ((memN _).1 (hm h1))

theorem eventually_char_one {v : ℕ → QPlace} {φ : ℕ → GQ} (hφ : ∀ m, (v m).IsFrob (φ m))
    (hne : ∀ᶠ m in NatHyperfilter, (v m).char ≠ p) (he : eps p (ofSeq p φ) = 1) (e : ℕ) :
    ∀ᶠ m in NatHyperfilter, (((v m).char : ℕ) : ZMod (p ^ e)) = 1 := by
  have h1 : ulim φ ∈ (epsMod p e).ker := by
    rw [MonoidHom.mem_ker]
    have : Cheb.padicCyclotomicCharacter₂ p (ulim φ) = 1 := by rw [← toAbsGaloisRat_ofSeq, ← Cheb.eps_apply, he]
    simp [epsMod, this]
  have h2 : ∀ᶠ m in NatHyperfilter, φ m ∈ (epsMod p e).ker :=
    tendsto_ultralimit φ ((isOpen_ker_epsMod e).mem_nhds h1)
  filter_upwards [h2, hne] with m hm hc
  have := congrArg (PadicInt.toZModPow e) (Cheb.padicCyclotomicCharacter_frobenius hc (hφ m))
  rw [map_mul, map_one, map_natCast] at this
  have h3 : (PadicInt.toZModPow e) (Cheb.padicCyclotomicCharacter₂ p (φ m) : ℤ_[p]) = 1 := by
    have := congrArg Units.val (MonoidHom.mem_ker.1 hm)
    rwa [epsMod_val] at this
  rwa [h3, one_mul] at this

theorem isFieldSeq_fixed {K : LimitField p} (hK : IsFixedField (K : Subgroup (𝔾 p))) :
    Z.IsFieldSeq (K : Subgroup (𝔾 p)) fun _ => (K : Subgroup (𝔾 p)).comap (ofAbsGaloisRat p) := fun s => by
  let N : OpenSubgroup GQ := ⟨(K : Subgroup (𝔾 p)).comap (ofAbsGaloisRat p), FixedSeq.isOpen_comap hK⟩
  rw [← FixedSeq.ofAbsGaloisRat_mem hK]
  exact Z.toGQ_ofSeq_mem_iff_eventually N s

theorem ofQ_mem_prime_iff {K : LimitField p} (hK : IsFixedField (K : Subgroup (𝔾 p))) (u v : QPlace) :
    Place.ofQ p v ∈ (Place.ofQ p u).prime K ↔ v ∈ Z.primeOf ((K : Subgroup (𝔾 p)).comap (ofAbsGaloisRat p)) u :=
  ((isFieldSeq_fixed hK).prime (fun _ => u) (fun _ => v)).trans eventually_const

theorem ofQ_mem_pPlaces_iff (v : QPlace) : Place.ofQ p v ∈ pPlaces p ↔ v.char = p :=
  (Cheb.char_eq_const (v := fun _ => v)).trans eventually_const

theorem exists_stages (D : Setting p) {S : D.K.Lev} {Q : Type} [Fintype Q] (q : Q → ℕ → QPlace)
    (hS : S.set = pPlaces p ∪ ⋃ i, (Place.ofSeq p (q i)).prime D.F) :
    ∃ lev : ℕ → D.K.Lev, Stages S lev ∧ ∀ m, (lev m).set = pPlaces p ∪ ⋃ i, (Place.ofQ p (q i m)).prime D.F := by
  classical
  have hF := F_fixed D
  have KF : ∀ g ∈ D.K.G, g ∈ (D.F : Subgroup (𝔾 p)) := fun g hg => D.K_le_F hg
  let T : ℕ → Set (Place p) := fun m => pPlaces p ∪ ⋃ i, (Place.ofQ p (q i m)).prime D.F
  have charT : ∀ m, ∀ w ∈ T m, w.char = Filter.Germ.const p ∨ ∃ i, w.char = Filter.Germ.const (q i m).char := by
    intro m w hw
    rcases hw with hw | hw
    · exact .inl hw
    · obtain ⟨i, g, -, rfl⟩ := Set.mem_iUnion.1 hw
      exact .inr ⟨i, by rw [Place.char_smul, Place.ofQ, Place.char_ofSeq]; rfl⟩
  have isLev : ∀ m, IsLevel D.K.G (T m) := fun m => by
    refine ⟨⟨fun g hg w hw => ?_, ?_⟩, Set.subset_union_left⟩
    · rcases hw with hw | hw
      · exact .inl (Place.smul_mem_pPlaces.2 hw)
      · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hw
        exact .inr (Set.mem_iUnion.2 ⟨i, (Place.isPrimeSet_prime _ _).1 g (KF g hg) w hi⟩)
    · refine (Set.Finite.insert (Filter.Germ.const p) (Set.finite_range fun i => Filter.Germ.const (q i m).char)).subset ?_
      rintro _ ⟨w, hw, rfl⟩
      rcases charT m w hw with h | ⟨i, h⟩
      · exact .inl h
      · exact .inr ⟨i, h.symm⟩
  refine ⟨fun m => ⟨T m, isLev m⟩, ⟨⟨Fintype.card Q + 1, fun m => ⟨insert p (Finset.univ.image fun i => (q i m).char), ?_, ?_⟩⟩, ?_⟩,
    fun m => rfl⟩
  · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_image_le.trans (by simp)))
  · intro w hw
    rcases charT m w hw with h | ⟨i, h⟩
    · exact ⟨p, Finset.mem_insert_self _ _, h.symm⟩
    · exact ⟨(q i m).char, Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩), h.symm⟩
  · intro v
    change Place.ofSeq p v ∈ S.set ↔ ∀ᶠ m in NatHyperfilter, Place.ofQ p (v m) ∈ T m
    simp only [T, hS, Set.mem_union, Set.mem_iUnion, Ultrafilter.eventually_or, Ultrafilter.eventually_exists_iff]
    refine or_congr ((Cheb.char_eq_const (v := v)).trans (eventually_congr (.of_forall fun m => (ofQ_mem_pPlaces_iff (v m)).symm)))
      (exists_congr fun i => ?_)
    exact ((isFieldSeq_fixed hF).prime (q i) v).trans
      (eventually_congr (.of_forall fun m => (ofQ_mem_prime_iff hF (q i m) (v m)).symm))

theorem k_fixed (D : Setting p) : IsFixedField (D.k : Subgroup (𝔾 p)) := fun g h => ⟨F_fixed D g h, D.E.fixed g h⟩

theorem exists_tame (D : Setting p) {A : D.Cls} {S : D.K.Lev} (lev : D.IsLevel A.set S) :
    ∃ (Q : Type) (_ : Fintype Q) (q : Q → ℕ → QPlace) (τ φ : Q → ℕ → GQ),
      IsReps (D.F : Subgroup (𝔾 p)) (tames S) (fun i => Place.ofSeq p (q i)) ∧
      (∀ i, (Place.ofSeq p (q i)).IsTau D.K.G (ofSeq p (τ i))) ∧
      (∀ i, (Place.ofSeq p (q i)).IsFrob D.K.G (ofSeq p (φ i))) ∧
      (∀ i, IsPair (D.k : Subgroup (𝔾 p)) (.ofSeq p (q i)) 0 (ofSeq p (τ i)) (ofSeq p (φ i))) ∧
      (∃ lev' : ℕ → D.K.Lev, Stages S lev' ∧ ∀ m, (lev' m).set = pPlaces p ∪ ⋃ i, (Place.ofQ p (q i m)).prime D.F) ∧
      (∀ i (e : ℕ), ∀ᶠ m in NatHyperfilter, IsPair (D.k : Subgroup (𝔾 p)) (.ofQ p (q i m)) (p ^ e) (ofAbsGaloisRat p (τ i m)) (ofAbsGaloisRat p (φ i m))) := by
  classical
  have stP : IsStable (D.F : Subgroup (𝔾 p)) (pPlaces p) := fun g _ w h => Place.smul_mem_pPlaces.2 h
  have hSP : IsPrimeSet (D.F : Subgroup (𝔾 p)) S.set := ⟨lev.stable, S.isLevel.toIsPrimeSet.finite⟩
  have hT : IsPrimeSet (D.F : Subgroup (𝔾 p)) (tames S) := hSP.diff stP
  obtain ⟨n, w', hw'⟩ := hT.exists_reps (K := D.F)
  have memA : ∀ i, w' i ∈ A.set := fun i => (lev.mem (w' i) (hw'.mem i).1).resolve_left (hw'.mem i).2
  choose q hq using fun i => Z.exists_ofSeq_mem_prime D.F (w' i)
  have reps : IsReps (D.F : Subgroup (𝔾 p)) (tames S) (fun i => Place.ofSeq p (q i)) := isReps_of_conj hw' hT.stable hq
  have qA : ∀ i, Place.ofSeq p (q i) ∈ A.set := fun i => by
    obtain ⟨g, hg, e⟩ := hq i; exact e ▸ A.stable g hg _ (memA i)
  have mov : ∀ i, (Place.ofSeq p (q i)).IsMoving := fun i => A.moving _ (qA i)
  have hDΓ : ∀ i, (Place.ofSeq p (q i)).D ≤ D.Γ := fun i => A.split _ (qA i)
  have hDK : ∀ i, (Place.ofSeq p (q i)).D ≤ D.K.G := fun i => (hDΓ i).trans D.Γ_le_K
  have hDk : ∀ i, (Place.ofSeq p (q i)).D ≤ (D.k : Subgroup (𝔾 p)) := fun i x hx => D.K_le_k (hDK i hx)
  have hne : ∀ i, ∀ᶠ m in NatHyperfilter, (q i m).char ≠ p := fun i =>
    (Cheb.isMoving_iff.1 (mov i) p).mono fun m h => h.ne'
  choose τ hτ using fun (i : Fin n) (m : ℕ) => (q i m).exists_isTameGen
  have hφex : ∀ (i : Fin n) (m : ℕ), ∃ φ, (q i m).IsFrob φ ∧ ((q i m).char ≠ p → (Place.ofQ p (q i m)).tame (ofAbsGaloisRat p φ) = 0) :=
    fun i m => by
      by_cases hc : (q i m).char = p
      · obtain ⟨φ, h⟩ := (q i m).exists_isFrob; exact ⟨φ, h, fun h' => absurd hc h'⟩
      · obtain ⟨φ, h, h0⟩ := exists_frobenius_tame_eq_zero (p := p) hc; exact ⟨φ, h, fun _ => h0⟩
  choose φ hφ hφ0 using hφex
  have TI : ∀ i, ofSeq p (τ i) ∈ (Place.ofSeq p (q i)).I := fun i => by
    rw [Place.I_ofSeq]; exact Cheb.mem_limSub (.of_forall fun m => (hτ i m).1)
  have PD : ∀ i, ofSeq p (φ i) ∈ (Place.ofSeq p (q i)).D := fun i => by
    rw [Place.D_ofSeq]; exact Cheb.mem_limSub (.of_forall fun m => (hφ i m).mem_D)
  have hu : ∀ i, IsUnit ((Place.ofSeq p (q i)).tame (ofSeq p (τ i))) := fun i =>
    PadicInt.isUnit_iff.2 (Cheb.norm_tame (hne i) (hτ i))
  have isTau : ∀ i (K' : Subgroup (𝔾 p)), (Place.ofSeq p (q i)).D ≤ K' → (Place.ofSeq p (q i)).IsTau K' (ofSeq p (τ i)) :=
    fun i K' hK => ⟨⟨TI i, hK ((Place.ofSeq p (q i)).I_le_D (TI i))⟩, fun σ _ => (hu i).dvd⟩
  have isFrob : ∀ i (K' : Subgroup (𝔾 p)), (Place.ofSeq p (q i)).D ≤ K' → (Place.ofSeq p (q i)).IsFrob K' (ofSeq p (φ i)) :=
    fun i K' hK => ⟨hK (PD i), ofSeq p (φ i), Place.isFrobQ_ofSeq (hφ i),
      by rw [resDeg_eq_one hK, pow_one, inv_mul_cancel]; exact one_mem _⟩
  have epsP : ∀ i, eps p (ofSeq p (φ i)) = 1 := fun i => (D.mem_Γ.1 (hDΓ i (PD i))).2
  refine ⟨Fin n, inferInstance, q, τ, φ, reps, fun i => isTau i _ (hDK i), fun i => isFrob i _ (hDK i), fun i => ?_, ?_, ?_⟩
  · exact isPair_limit (K := D.k) ⟨⟨mov i, isTau i _ (hDk i), isFrob i _ (hDk i)⟩,
      ⟨mov i, fun g hg => (D.mem_Γ.1 (hDΓ i hg.1)).2⟩⟩
  · refine exists_stages D q (Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩)
    · by_cases hp : x ∈ pPlaces p
      · exact .inl hp
      · obtain ⟨i, g, hg, e⟩ := reps.surj x ⟨hx, hp⟩
        exact .inr (Set.mem_iUnion.2 ⟨i, g, hg, e⟩)
    · rcases hx with hx | hx
      · exact S.isLevel.pPlaces_subset hx
      · obtain ⟨i, g, hg, rfl⟩ := Set.mem_iUnion.1 hx
        exact lev.stable g hg _ (reps.mem i).1
  · intro i e
    filter_upwards [hne i, eventually_D_le (k_fixed D) (hDk i), eventually_char_one (hφ i) (hne i) (epsP i) e]
      with m h1 h2 h3
    exact isPair_stage h1 h2 (hτ i m) (hφ i m) (hφ0 i m h1) h3

end ArtinAllFields.EF.MC.ParallelDensity.MarkingLevels
