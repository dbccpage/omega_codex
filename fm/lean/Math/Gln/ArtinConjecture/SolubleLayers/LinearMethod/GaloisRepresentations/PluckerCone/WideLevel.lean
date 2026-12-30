import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.FittingIdeals.KuriharaNumbers
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.LargeModuli.Existence
noncomputable section
namespace ArtinSoluble.L.Rep.PluckerCone
open Lines Polynomial IsLocalRing
open Fix (Lev 𝔸 univ chi lower at')
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {Λ R ι κ : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] [CommRing R]
  {S : Lev D.K} {Q : ι → Marked p} {K : LimitField p} {Y Z : Set (Place p)}

theorem isNew_sum {P : κ → Marked p} (hQ : IsNew K Z Q) (hP : IsNew K Z P) (h : ∀ j, (P j).w ∉ primes K Q) : IsNew K Z (Sum.elim Q P) := by
  refine ⟨Sum.rec hQ.deep hP.deep, Sum.rec hQ.not_mem hP.not_mem, ?_⟩
  rintro (i | i) (j | j) g hg e
  · exact congrArg _ (hQ.inj i j g hg e)
  · exact (h j (Set.mem_iUnion.2 ⟨i, g, hg, e⟩)).elim
  · exact (h i (Set.mem_iUnion.2 ⟨j, g⁻¹, inv_mem hg, inv_smul_eq_iff.2 e.symm⟩)).elim
  · exact congrArg _ (hP.inj i j g hg e)

theorem exists_marks (h : IsPrimeSet K Y) (hd : ∀ w ∈ Y, w.IsDeep K ∧ w ∉ Z) :
    ∃ (n : ℕ) (P : Fin n → Marked p), IsNew K Z P ∧ primes K P = Y := by
  obtain ⟨n, v, hv⟩ := h.exists_reps
  choose P e o using fun i => (hd _ (hv.mem i)).1.1.exists_marked K
  obtain rfl := funext e
  exact ⟨n, P, ⟨fun i => ⟨o i, (hd _ (hv.mem i)).1⟩, fun i => (hd _ (hv.mem i)).2, hv.inj⟩, Set.ext fun w => Set.mem_iUnion.trans
    ⟨fun ⟨i, g, hg, e⟩ => e ▸ h.stable g hg _ (hv.mem i), hv.surj w⟩⟩

variable (D Q) in
abbrev frobeniusElements₂ (i : ι) : D.GK := inK D.K (Q i).φ

variable (S Q) in
def Off (g : D.GK) : Prop := D.B.ell g ≠ 0 ∨
  ∃ a : Cl D.K.toSubgroup S.S →ₜ* Multiplicative ℤ_[p], (∀ i, a (toCl _ _ (frobeniusElements₂ D Q i)) = 1) ∧ a (toCl _ _ g) ≠ 1

variable (S Q) in
structure Room : Prop where
  good : D.IsGoodModulus S.S
  tame : AreTame S fun i => (frobeniusElements₂ D Q i : 𝔾 p)
  dec : ∀ w ∉ primes D.K Q, w ∈ S.S ∨ D.c • w ∈ S.S ∪ primes D.K Q → ∃ g : D.GK, ↑g ∈ w.D ∧ Off S Q g
  ram : ∃ v ∈ S.S \ D.pR, ∃ g : D.GK, ↑g ∈ v.I ∧ Off S Q g

theorem exists_room [IsLocalRing R] [Fintype ι] [DecidableEq ι] (x : 𝔸 D.B Λ S →+* R) (hS : D.IsGoodModulus S.S)
    (hQ : IsNew D.K S.S Q) (good : ∀ i, D.Good (Q i).w) {v} (hv : v ∈ S.S \ D.pR) :
    ∃ T : Lev D.K, S.S ⊆ T.S ∧ Room T Q ∧ ∀ w ∈ T.S \ S.S, w ∉ primes D.K Q ∧
      ∀ φ : D.GK, w.IsFrob D.K φ → ∀ P : Λ[X], P.coeff 0 = 1 → IsUnit (x (at' D.B S φ P)) := by
  have gd : ∀ w ∈ primes D.K Q, D.Good w ∧ w.IsDeep D.K := fun w h => by
    obtain ⟨i, g, hg, rfl⟩ := Set.mem_iUnion.1 h
    exact ⟨(D.good_smul (D.K_le_F hg)).2 (good i), (hQ.deep i).deep.smul hg⟩
  have hZ : D.IsGoodModulus (S.S ∪ primes D.K Q) := ⟨⟨S.level.union (isPrimeSet_primes _ Q), fun _ h => .inl (hS.R_subset h)⟩,
    fun w h => h.elim (hS.good w) fun h _ => (gd w h).1, fun w h => h.elim (hS.deep w) fun h _ => (gd w h).2⟩
  obtain ⟨U, le, hU, cU⟩ := hZ.exists_cStable
  obtain ⟨n, P, hP, eP⟩ := exists_marks (K := D.K) (Z := pPlaces p)
    (hU.toIsPrimeSet.diff ((isLevel_pPlaces _).union (isPrimeSet_primes _ Q)).stable) fun w h => ⟨hU.deep w h.1 (h.2 ∘ .inl), h.2 ∘ .inl⟩
  have mP (j) := eP.le (hP.isReps.mem j)
  have new := isNew_sum (hQ.anti hS.pPlaces_subset) hP fun j => (mP j).2 ∘ .inr
  obtain ⟨V, UV, hV, cV, tame, un⟩ := exists_tame x (T := ⟨U, hU.toIsLevel⟩) hU (fun _ h => le (.inl h)) new
    (Sum.rec (fun i => le (.inr (hQ.isReps.mem i))) fun j => (mP j).1) (isPrimeSet_empty _)
  have ps := V.level.toIsPrimeSet.diff hU.stable
  let T : Lev D.K := ⟨S.S ∪ V.S \ U, S.level.union ps⟩
  have TV : T.S ⊆ V.S := fun _ h => h.elim (fun h => UV (le (.inl h))) And.left
  choose a a0 a1 a2 using tame
  have desc (j) (h : ∀ i, .inl i = j → (Sum.elim Q P i).w ∈ S.S) :
      ∃ b : Cl D.K.toSubgroup T.S →ₜ* Multiplicative ℤ_[p], ∀ g, b (cl _ _ g) = a j (cl _ _ g) := by
    let f := (a j).comp (toCl D.K.toSubgroup V.S)
    refine (ArtinSoluble.Aux.exists_cl (K := D.K) (S := T.S) f fun w hw => ?_).imp fun b e g => ?_
    swap
    · by_cases hg : g ∈ D.K.toSubgroup
      · rw [e g hg, cl_of_mem hg]; rfl
      · simp only [cl, dif_neg hg, map_one]
    by_cases m : w ∉ U
    · exact fun g hg => (congrArg (a j) ((cl_coe g).symm.trans (cl_eq_one_of_mem_I (fun h => hw (.inr ⟨h, m⟩)) hg))).trans (map_one _)
    obtain ⟨i, hi⟩ : ∃ i, w ∈ (Sum.elim Q P i).w.prime D.K := Sum.exists.2 <| or_iff_not_imp_left.2 fun k => Set.mem_iUnion.1 <|
      eP.ge ⟨not_not.1 m, not_or_intro (hw <| .inl <| hS.pPlaces_subset ·) (k ∘ Set.mem_iUnion.1)⟩
    refine ArtinSoluble.Aux.unram_of_mem_prime _ hi fun g hg => ?_
    have τ := (new.deep i).isTau
    obtain ⟨g', k, e⟩ := τ.I_le (K := D.K) (new.deep i).deep.1 (H := f.ker.map D.K.toSubgroup.subtype)
      (D.K.isClosed.isClosedMap_subtype_val _ (isClosed_eq f.continuous continuous_const))
      ⟨⟨_, τ.1.2⟩, (congrArg (a j) (cl_of_mem τ.1.2).symm).trans (a2 j (.inl i) fun e => by
        obtain ⟨g, hg, rfl⟩ := hi; exact hw (.inl (hS.stable g hg _ (h i e)))), rfl⟩ ⟨hg, g.2⟩
    exact Subtype.ext e ▸ k
  have off (j) (h : ∀ i, .inl i = j → (Sum.elim Q P i).w ∈ S.S) (ne : ∀ i, .inr (.inl i) ≠ j) (g : D.GK) (e : a j (cl _ _ g) = .ofAdd 1)
      (u : D.GK) : Off T Q (u * g * u⁻¹) := by
    obtain ⟨b, hb⟩ := desc j h
    refine .inr ⟨b, fun i => ?_, ?_⟩
    · rw [← cl_coe, hb, coe_φ (hQ.deep i)]; exact a2 j _ (ne i)
    · rw [map_mul (toCl _ _), map_mul (toCl _ _), map_inv, mul_inv_cancel_comm, ← cl_coe, hb, e]; simp
  refine ⟨T, Set.subset_union_left, ⟨⟨⟨T.level, fun _ h => .inl (hS.R_subset h)⟩, fun w h => hV.good w (TV h), fun w h => hV.deep w (TV h)⟩,
    fun i => ?_, fun w nQ h => ?_, v, ⟨.inl hv.1, hv.2⟩, ?_⟩, fun w h => have k := h.1.resolve_left h.2; ⟨fun m => k.2 (le (.inr m)), fun φ f => ((un w k).2 φ f).2⟩⟩
  · obtain ⟨b, hb⟩ := desc (.inr (.inl i)) (by simp)
    use b
    simp only [hb, coe_φ (hQ.deep _)]
    exact ⟨a0 _, a1 (.inr (.inl i)), fun j h => a2 _ (.inr (.inl j)) (by simpa)⟩
  · by_cases np : w ∈ pPlaces p
    · obtain ⟨g, I, m, e⟩ := D.B.exists_ell_ne D.K np
      exact ⟨⟨g, m⟩, w.I_le_D I, .inl e⟩
    obtain h | h : w ∈ U ∨ w ∈ V.S \ U := by
      obtain (h | h) | (h | h) | h := h
      exacts [.inl (le (.inl h)), .inr h, .inl (cU.mem_of_c_smul hU.stable w (le (.inl h))), .inr (cV.mem_of_c_smul ps.stable w h),
        .inl (cU.mem_of_c_smul hU.stable w (le (.inr h)))]
    · obtain ⟨j, u, hu, rfl⟩ := Set.mem_iUnion.1 (eP.ge ⟨h, not_or_intro np nQ⟩)
      refine ⟨_, ?_, off (.inr (.inr j)) (by simp) (by simp) (inK _ (P j).φ) (by rw [coe_φ (hP.deep j)]; exact a1 (.inr (.inr j))) ⟨u, hu⟩⟩
      exact Place.conj_mem_D_smul.2 (φ_mem_D (hP.deep j))
    · obtain ⟨φ, f⟩ := w.exists_isFrob D.K
      exact ⟨⟨φ, f.1⟩, f.mem_D, .inl ((un w h).2 ⟨φ, f.1⟩ f).1⟩
  · obtain ⟨j, u, hu, rfl⟩ := Set.mem_iUnion.1 (eP.ge ⟨le (.inl hv.1), not_or_intro (hv.2 ∘ .inl) (hQ.disjoint hS.stable · hv.1)⟩)
    refine ⟨_, ?_, off (.inl (.inr j)) (by rintro _ ⟨⟩; exact (hS.stable.smul_mem_iff hu).1 hv.1) (by simp) (inK _ (P j).τ)
      (by rw [coe_τ (hP.deep j)]; exact a1 (.inl (.inr j))) ⟨u, hu⟩⟩
    exact Place.conj_mem_I_smul.2 (τ_mem_I (hP.deep j))

end ArtinSoluble.L.Rep.PluckerCone
