import Gln.ArtinConjecture.AllFields.Lifts.LinkedCharacters.IdealUnderRetraction
import Gln.ArtinConjecture.AllFields.Lifts.LinkedCharacters.RingTheory
import Gln.ArtinConjecture.AllFields.Lifts.TamePrimeDefs
noncomputable section
open scoped Classical
namespace ArtinAllFields.GaloisLifts.LinkedCharacters
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing CyclicPatchedModules MovedPoints
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n : ℕ} {O Γ R M : Type} [CommRing O] [IsCoef p O] [CommGroup M]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing R] {Pa : Patched E O} {e : ℕ → Bool}

variable (S n) in
def ell : Set (S.Fam (n + 1)) := {I | ∀ v, v.1.place ∈ E.P → Fin.last n ∈ I v}

theorem isSupport_ell : S.IsSupport (ell S n) := fun I J b m v k => by
  simpa [Finset.Nonempty] using (Finset.card_pos.2 ⟨_, Finset.mem_filter.2 ⟨m v k, le_rfl⟩⟩).trans_le (((b v).2 (Fin.last n)).2 k)

theorem Sat.mem_iff {δ : S.Tor (n + 2) → M} (h : Sat δ) (he : e (n + 1) = true) {J} (c : S.Contributes δ J) : J ∈ S.ends e _ ↔ J ∈ ell S _ := by
  obtain ⟨w, hw⟩ := E.P_nonempty
  obtain ⟨u, hu⟩ : ∃ v : S.primes, v.1.place ∈ E.P := ⟨⟨_, S.prime_mem_primes.2 (S.isLevel.pPlaces_subset (E.P_subset hw))⟩, by
    rw [← F.mover_smul]; exact ((E.isPrimeSet_P F.le).stable.smul_mem_iff (F.mover_mem w)).2 hw⟩
  obtain ⟨K, k, eq⟩ := h J c
  replace eq (v m) := eq v (E.P_subset m)
  have cd (v) : (J v).card = K.card := by obtain ⟨r, -, -, k⟩ := c.1; rw [← eq u hu, k, k]
  obtain rfl | rfl := k
  · refine iff_of_true ⟨⟨_, fun v => ⟨cd v, fun i => ⟨fun _ => ?_, fun m => by rw [eq v m]⟩⟩⟩, fun K k => ⟨Fin.last _, ?_⟩⟩ fun v m => by simp [eq v m]
    · by_cases l : i = Fin.last _ <;> simp [l, Fin.le_last, cd, Finset.filter_singleton]
    · rw [← k u, eq u hu]; simp [he]; exact fun _ => ne_of_lt
  refine iff_of_false (fun ⟨⟨K, b⟩, k⟩ => ?_) fun k => by simpa [eq u hu] using k u hu
  obtain ⟨m, a, b, c⟩ := k {Fin.last _}ᶜ (PolarWords.squeeze (b := b) fun v => ⟨(cd v).symm, fun i => ⟨fun _ => by
    by_cases l : i = Fin.last _; simp [l, Fin.le_last, cd]
    refine Finset.card_le_card fun j m => ?_
    simp at m ⊢; exact ⟨(m.2.trans_lt (Fin.lt_last_iff_ne_last.2 l)).ne, m.2⟩, fun m => by rw [eq v m]⟩⟩)
  have z : e m = false := by simpa using c 0 a
  obtain rfl : m = Fin.last _ := by simpa [z] using b
  simp [he] at z

theorem exists_unit [IsLocalRing R] (x : Pt O (S.Tor n) R) :
    ∃ b, IsUnit (x b) ∧ ∀ I, S.IsFamily I → ¬ S.Contributes (x.map (residue R)).chr I → b ∈ S.famIdeal O I := by
  have k (I : {I // S.IsFamily I ∧ ¬ S.Contributes (x.map (residue R)).chr I}) : ∃ b ∈ S.famIdeal O I.1, b ∉ RingHom.ker (x.map (residue R)) :=
    SetLike.not_le_iff_exists.1 fun h => I.2.2 ⟨I.2.1, fun a m => (Pt.augIdeal_le_ker _).1 h _ ⟨a, m, rfl⟩⟩
  choose b m u using k
  refine ⟨∏ I ∈ (Set.toFinite .univ).toFinset, b I, ?_, fun I f c => Ideal.prod_mem _ (by simp) (m ⟨I, f, c⟩)⟩
  rw [map_prod]; exact IsUnit.prod_iff.2 fun I _ => (residue_ne_zero_iff_isUnit _).1 (u I)

variable [IsCNL R] [PComplete p R] {y : (ℕ → Iwasawa O Γ) →+* R}

theorem exists_invol (et : PEtale p y) {φ : Γ →ₜ* Γ} (inv : ∀ g, φ (φ g) = g) (c : ∀ g, residue R (base y (of O (φ g))) = residue R (base y (of O g))) :
    ∃ s : R →+* R, s.comp y = movedPointPullback y φ ∧ (∀ r, s (s r) = r) ∧ ∀ r, residue R (s r) = residue R r := by
  have hp := PComplete.mem_maximalIdeal p R
  have k (r) : push O φ r - r ∈ ((maximalIdeal R).comap y).comap (Pi.constRingHom ℕ _) := by
    have : residue R (base y (push O φ r)) = residue R (base y (push O (.id Γ) r)) :=
      RingHom.congr_fun (Pt.pull_congr ((base y).map (residue R)) (φ := φ) (ψ := .id Γ) fun g => Units.ext (c g)) r
    rw [push_id] at this
    simp only [Ideal.mem_comap, map_sub]; exact Ideal.Quotient.eq.1 this
  have : IsAdicComplete (RingHom.ker (residue R)) R := by rw [ker_residue]; infer_instance
  obtain ⟨s, ⟨a, b⟩, -⟩ := et.lift (residue R) residue_surjective ⟨1, by simpa using (residue_eq_zero_iff _).2 hp⟩ (movedPointPullback y φ) (residue R) (RingHom.ext fun f =>
    (Ideal.Quotient.eq.2 (y.map_sub _ f ▸ Ideal.mem_comap.1 (Ideal.map_comap_le ((MovedPoints.mem_iff (x := push O φ ∘ f - f) rfl).2 fun m => k (f m))))).symm)
  have b := RingHom.congr_fun b
  have sy (f) : s (y f) = y fun m => push O φ (f m) := RingHom.congr_fun a f
  refine ⟨s, a, RingHom.congr_fun (et.ext _ (Ideal.le_radical hp) (x := s.comp s) (y := .id R) (RingHom.ext fun f => ?_) fun r => Ideal.Quotient.eq.1 ((b _).trans (b r))), b⟩
  simp only [RingHom.comp_apply, sy, push_push', show φ.comp φ = .id Γ from DFunLike.ext _ _ inv, push_id]; rfl

theorem exists_sym (H : Pa.Imports) (hS : S.Ample) {δ : S.Tor (n + 2) →ₜ* Γ} (par : IsPar δ) (tame : TameAt Pa δ) (et : PEtale p y) (he : e (n + 1) = true)
    (sat : Sat (((base y).pull δ).map (residue R)).chr) {w : ℕ → List (S.LevelClassGroup → Iwasawa O Γ)} (hw : ∀ m, AllLetters (w m)) {k 𝔞 val}
    (df : OperatorCalculus.Defines y (maximalIdeal R) (Pa.onSeq δ e w) k 𝔞 val) (ne : 𝔞 ≠ ⊤) {v : S.primes} (fx : v.1.place.IsFixed) (np : v.1.place ∉ pPlaces p) {i j}
    (coll : ∀ h, base y (of O (δ (S.coroot v i j h))) - 1 ∈ maximalIdeal R) : ∃ s : R →+* R, (∀ r, s (s r) = r) ∧
      (∀ t, s (base y (of O (δ t))) = base y (of O (δ (S.perm v (.swap i j) t)))) ∧ 𝔞 ≤ (𝔞 ⊔ (sigmaIdeal O δ v).map (base y)).comap s := by
  obtain ⟨ρ, hρ⟩ := par
  obtain ⟨φ, hφ⟩ : ∃ φ : Γ →ₜ* Γ, ∀ g, φ g = g / δ (ρ g) * δ (S.perm v (.swap i j) (ρ g)) := ⟨.id Γ / δ.comp ρ * δ.comp ((S.perm v _).comp ρ), fun _ => rfl⟩
  have φδ (t) : φ (δ t) = δ (S.perm v (.swap i j) t) := by simp [hφ, hρ]
  have eδ : φ.comp δ = δ.comp (S.perm v (.swap i j)) := DFunLike.ext _ _ φδ
  obtain ⟨s, sy, ss, res⟩ := exists_invol et (φ := φ) (by simp [hφ, hρ, perm_perm]) fun g => by
    have one (h) : residue R (base y (of O (δ (S.coroot v i j h)))) = 1 := Ideal.Quotient.eq.2 (coll h)
    rw [← mul_one (residue R _), ← one (S.proj v (ρ g i) / S.proj v (ρ g j)), ← map_mul, ← map_mul, ← map_mul, hφ, mul_assoc, ← map_mul, perm_mul, div_mul_cancel]
  have sb (r) : s (base y r) = base y (push O φ r) := RingHom.congr_fun sy fun _ => r
  refine ⟨s, ss, fun t => by rw [sb, push_of, φδ], ?_⟩
  have hw' (m) := ls_pz_of_ls φ (hw m)
  obtain ⟨_, df'⟩ := defines_congr (w := Pa.onSeq δ e fun m => pz φ (w m)) df ne (null_words le_rfl ((Pa.ch δ).Z _ S) fun m =>
    List.forall₂_map_right_iff.2 <| List.forall₂_same.2 fun l k => H.Z_sub_mem hS (isSupport_ends e) le_rfl (hw m l k) (PolarWords.letter_push φ (hw m l k)) fun g =>
      (RingHom.sub_mem_ker_iff _).2 ((res _).symm.trans (congrArg _ (sb (l g)))))
  obtain ⟨L, hL⟩ : ∃ L : OperatorCalculus.Lift ((push O φ).toRingHom.compLeft ℕ) _ _, L.map (Pa.onSeq δ e w) = Pa.onSeq (δ.comp (S.perm v (.swap i j))) e fun m => pz φ (w m) := by
    obtain ⟨L, h, -⟩ := ((H.ample hS Γ).basic δ _ (isSupport_ends e)).ext φ _ eδ.symm
    obtain ⟨M, hM⟩ := OperatorCalculus.Lift.exists_pi (Y := fun _ : ℕ => (Pa.ch δ).Y (S.ends e _)) id fun _ => L
    refine ⟨M, (hM _).trans (congrArg _ (funext fun m => ?_))⟩
    simp only [Patched.on, Chains.word, map_list_prod, List.map_map]
    exact congrArg _ (List.map_congr_left fun l hl => h S le_rfl l (hw m l hl))
  obtain ⟨b, u, hb⟩ := exists_unit ((base y).pull δ)
  have u' : IsUnit (base y (push O (δ.comp (S.perm v (.swap i j))) b)) := by
    rw [← eδ, ← push_push', ← sb, ← residue_ne_zero_iff_isUnit, res, residue_ne_zero_iff_isUnit]; exact u
  obtain ⟨α, β, ca, cb, int, -, ab⟩ := tame.swap v fx np (.swap i j) _ isSupport_ell fun I m J k u hu => k u (fun e => np (e ▸ E.P_subset hu)) ▸ m u hu
  have key (T : Type) [CommRing T] (g : R →+* T) (nil : IsNilpotent ((maximalIdeal R).map g)) (le : sigmaIdeal O δ v ≤ RingHom.ker (base (g.comp y))) :
      𝔞.map (g.comp s) ≤ 𝔞.map g := by
    obtain ⟨c, eq, -⟩ := df T (g.comp s) (nil.imp fun m k => bot_unique ((Ideal.pow_right_mono (Ideal.map_le_of_le_comap fun r m =>
      Ideal.mem_map_of_mem g (by rwa [← residue_eq_zero_iff, res, residue_eq_zero_iff])) m).trans k.le))
    rw [RingHom.comp_assoc, sy] at c eq
    rw [← (OperatorCalculus.Cuts.ideal_lift (x := g.comp y) L c).trans eq, hL, ← (df' T g nil).2.1]
    refine (support_le (x := g.comp y) H hS isSupport_ell (isSupport_ends e) (fun I f k => hb I f fun c => k (sat.mem_iff he c).symm) (u'.map g) hw').trans
      (.trans ?_ (support_le (x := g.comp y) (δ := δ) H hS (isSupport_ends e) isSupport_ell (fun I f k => hb I f (mt (sat.mem_iff he) k)) (u.map g) hw'))
    exact seq_le le cb ca ab (isUnit_one.map _) ((Pa.ch _).Z _ S) ((Pa.ch _).Z _ S) fun m l k => (int (.zeta S le_rfl l (hw' m l k))).2
  intro r m
  generalize hA : 𝔞 ⊔ _ = A
  rw [Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem, ← Submodule.mem_bot R, ← (maximalIdeal R).iInf_pow_smul_eq_bot_of_isLocalRing Ideal.IsPrime.ne_top', Submodule.mem_iInf]
  intro d
  rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, ← Ideal.Quotient.eq_zero_iff_mem]
  let g := (Ideal.Quotient.mk ((maximalIdeal R ^ d).map (Ideal.Quotient.mk A))).comp (Ideal.Quotient.mk A)
  have le := sup_le_iff.1 (hA.le.trans (c := RingHom.ker g) fun a m => by simp [g, Ideal.Quotient.eq_zero_iff_mem.2 m])
  exact ((Ideal.map_eq_bot_iff_le_ker g).2 le.1).le (key _ g ⟨d, by rw [← Ideal.map_pow, ← Ideal.map_map]; exact Ideal.map_quotient_self _⟩
    (fun _ k => le.2 (Ideal.mem_map_of_mem _ k)) (Ideal.mem_map_of_mem _ m))

end ArtinAllFields.GaloisLifts.LinkedCharacters
