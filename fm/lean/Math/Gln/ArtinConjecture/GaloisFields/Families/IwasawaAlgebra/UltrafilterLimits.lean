import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.CompletedGroupRings
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
set_option autoImplicit false
open Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F8R_S
open ArtinSoluble ArtinSoluble.Iwasawa ArtinGalois.Fam
variable {p : ℕ} {O : Type} [CommRing O] {G : Type} [CommGroup G] [TopologicalSpace G]

theorem eq_comp_proj [IsFiniteZpModule p G] [PComplete p O] {R : Type} [CommRing R] (F : Iwasawa O G →+* R)
    (U : OpenSubgroup G) (K : Level O U →+* R)
    (hA : ∀ a, F (algebraMap O _ a) = K (proj U (algebraMap O (Iwasawa O G) a)))
    (hG : ∀ g, F (of O g) = K (proj U (of O g))) (x : Iwasawa O G) : F x = K (proj U x) := by
  obtain ⟨y, (hy : F y = K (proj U y)), e⟩ := exists_proj_eq U (F.eqLocus (K.comp (proj U).toRingHom)) hA hG (proj U x)
  have hk : augIdeal O (U : Set G) ≤ RingHom.ker F := augIdeal_le.2 fun g hg => by
    rw [RingHom.mem_ker, map_sub, hG, proj_of, (QuotientGroup.eq_one_iff g).2 hg, ← MonoidAlgebra.one_def, map_one,
      map_one, sub_self]
  have h : F (x - y) = 0 := hk (by rw [← ker_proj, RingHom.mem_ker, map_sub, e, sub_self])
  rw [map_sub, sub_eq_zero] at h
  rw [h, hy, e]

theorem finite_level [IsFiniteZpModule p G] (U : OpenSubgroup G) : Finite (G ⧸ U.toSubgroup) :=
  U.toSubgroup.quotient_finite_of_isOpen U.isOpen

theorem mem_span_level [IsFiniteZpModule p G] {U : OpenSubgroup G} {y : Level O U} {k : ℕ} :
    y ∈ Ideal.span {((p : Level O U)) ^ k} ↔ ∀ g, y.coeff g ∈ Ideal.span {(p : O) ^ k} := by
  have key : ∀ (z : Level O U) g, ((p : Level O U) ^ k * z).coeff g = (p : O) ^ k * z.coeff g := fun z g => by
    rw [← Nat.cast_pow, ← Nat.cast_pow, ← nsmul_eq_mul, ← nsmul_eq_mul, MonoidAlgebra.coeff_smul]; simp
  simp only [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨z, rfl⟩ g; exact ⟨_, key z g⟩
  · intro h
    choose c hc using h
    have := finite_level U
    have := Fintype.ofFinite (G ⧸ U.toSubgroup)
    refine ⟨∑ g, MonoidAlgebra.single g (c g), ?_⟩
    ext g
    rw [key, hc]
    simp [Finsupp.single_apply]

variable (p) in
def IsPCompleteWithFiniteQuotients (O : Type) [CommRing O] : Prop := PComplete p O ∧ ∀ k : ℕ, Finite (O ⧸ Ideal.span {(p : O) ^ k})

theorem IsPCompleteWithFiniteQuotients.sep (hO : IsPCompleteWithFiniteQuotients p O) {a : O} (h : ∀ k : ℕ, a ∈ Ideal.span {(p : O) ^ k}) : a = 0 := by
  have := hO.1.out
  refine IsHausdorff.haus' (I := Ideal.span {(p : O)}) a fun k => ?_
  rw [SModEq.zero, Ideal.span_singleton_pow, smul_eq_mul, Ideal.mul_top]
  exact h k

theorem IsPCompleteWithFiniteQuotients.exists_padic_hyperfilter_limit (hO : IsPCompleteWithFiniteQuotients p O) (a : ℕ → O) :
    ∃ L, ∀ k : ℕ, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), a n - L ∈ Ideal.span {(p : O) ^ k} := by
  have := hO.1.out
  have hc : ∀ k : ℕ, ∃ c, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), a n - c ∈ Ideal.span {(p : O) ^ k} := by
    intro k
    have := hO.2 k
    obtain ⟨q, hq⟩ := Ultrafilter.eventually_exists_iff.1
      (Eventually.of_forall (f := ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ))
        (p := fun n => ∃ q : O ⧸ Ideal.span {(p : O) ^ k}, Ideal.Quotient.mk _ (a n) = q) fun n => ⟨_, rfl⟩)
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨c, hq.mono fun n hn => Ideal.Quotient.eq.1 hn⟩
  choose c hc using hc
  obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := Ideal.span {(p : O)}) c fun {i j} hij => by
    rw [SModEq.sub_mem, Ideal.span_singleton_pow, smul_eq_mul, Ideal.mul_top]
    obtain ⟨n, h1, h2⟩ := ((hc i).and (hc j)).exists
    have h2' := Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow (p : O) hij) h2
    simpa using sub_mem h2' h1
  refine ⟨L, fun k => (hc k).mono fun n hn => ?_⟩
  have := hL k
  rw [SModEq.sub_mem, Ideal.span_singleton_pow, smul_eq_mul, Ideal.mul_top] at this
  simpa using add_mem hn this

variable [IsFiniteZpModule p G] {x x' : ℕ → Iwasawa O G} {y y' : Iwasawa O G}

theorem level_sep (hO : IsPCompleteWithFiniteQuotients p O) {U : OpenSubgroup G} {z : Level O U}
    (h : ∀ k : ℕ, z ∈ Ideal.span {((p : Level O U)) ^ k}) : z = 0 := by
  ext g
  simpa using hO.sep fun k => mem_span_level.1 (h k) g

theorem iwLim_unique (hO : IsPCompleteWithFiniteQuotients p O) (h : IsIwasawaUltralimit p x y) (h' : IsIwasawaUltralimit p x y') : y = y' := by
  refine ArtinSoluble.Iwasawa.ext fun U => sub_eq_zero.1 (level_sep hO fun k => ?_)
  obtain ⟨n, h1, h2⟩ := ((h U k).and (h' U k)).exists
  simpa [map_sub] using sub_mem h2 h1

theorem iwLim_add (h : IsIwasawaUltralimit p x y) (h' : IsIwasawaUltralimit p x' y') : IsIwasawaUltralimit p (fun n => x n + x' n) (y + y') := fun U k =>
  ((h U k).and (h' U k)).mono fun n hn => by
    have := add_mem hn.1 hn.2
    rwa [← map_add, show x n - y + (x' n - y') = x n + x' n - (y + y') by ring] at this

theorem iwLim_mul (h : IsIwasawaUltralimit p x y) (h' : IsIwasawaUltralimit p x' y') : IsIwasawaUltralimit p (fun n => x n * x' n) (y * y') := fun U k =>
  ((h U k).and (h' U k)).mono fun n hn => by
    have := add_mem (Ideal.mul_mem_left _ (proj U (x n)) hn.2) (Ideal.mul_mem_right (proj U y') _ hn.1)
    rwa [← map_mul, ← map_mul, ← map_add, show x n * (x' n - y') + (x n - y) * y' = x n * x' n - y * y' by ring] at this

theorem iwLim_congr (h : IsIwasawaUltralimit p x y) (he : ∀ U, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), proj U (x n) = proj U (x' n)) :
    IsIwasawaUltralimit p x' y := fun U k => ((h U k).and (he U)).mono fun n hn => by
  rw [map_sub, ← hn.2, ← map_sub]; exact hn.1

theorem iwLim_of_eventually (he : ∀ U, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), proj U (x n) = proj U y) : IsIwasawaUltralimit p x y :=
  fun U k => (he U).mono fun n hn => by rw [map_sub, hn, sub_self]; exact Ideal.zero_mem _

theorem exists_iwLim (hO : IsPCompleteWithFiniteQuotients p O) (x : ℕ → Iwasawa O G) : ∃! y, IsIwasawaUltralimit p x y := by
  suffices h : ∃ y, IsIwasawaUltralimit p x y by
    obtain ⟨y, hy⟩ := h
    exact ⟨y, hy, fun y' h' => iwLim_unique hO h' hy⟩
  have hU : ∀ U : OpenSubgroup G, ∃ z : Level O U, ∀ k : ℕ,
      ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), proj U (x n) - z ∈ Ideal.span {((p : Level O U)) ^ k} := by
    intro U
    have := finite_level U
    have := Fintype.ofFinite (G ⧸ U.toSubgroup)
    choose L hL using fun g => hO.exists_padic_hyperfilter_limit fun n => (proj U (x n)).coeff g
    refine ⟨∑ g, MonoidAlgebra.single g (L g), fun k => (eventually_all.2 fun g => hL g k).mono fun n hn =>
      mem_span_level.2 fun g => ?_⟩
    simpa [Finsupp.single_apply] using hn g
  choose z hz using hU
  refine ⟨ArtinSoluble.Iwasawa.mk z fun U V h => sub_eq_zero.1 (level_sep hO fun k => ?_),
    fun U k => (hz U k).mono fun n hn => by rwa [map_sub, proj_mk]⟩
  obtain ⟨n, h1, h2⟩ := ((hz U k).and (hz V k)).exists
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.1 h1
  have h3 : transition O h (proj U (x n) - z U) ∈ Ideal.span {((p : Level O V)) ^ k} :=
    Ideal.mem_span_singleton.2 ⟨transition O h w, by rw [hw, map_mul, map_pow, map_natCast]⟩
  rw [map_sub, transition_proj] at h3
  simpa using sub_mem h2 h3

theorem exists_limHom (hO : IsPCompleteWithFiniteQuotients p O) {S : Type} [CommRing S] (F : S → ℕ → Iwasawa O G)
    (key : ∀ U : OpenSubgroup G, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
      ∃ K : S →+* Level O U, ∀ s, proj U (F s n) = K s) :
    ∃ l : S →+* Iwasawa O G, ∀ s x, IsIwasawaUltralimit p (F s) x ↔ l s = x := by
  choose l hl hu using fun s : S => exists_iwLim (p := p) hO (F s)
  have heq : ∀ {s y}, IsIwasawaUltralimit p (F s) y → l s = y := fun h => (hu _ _ h).symm
  refine ⟨{ toFun := l, map_one' := heq ?_, map_zero' := heq ?_, map_add' := fun s t => heq ?_, map_mul' := fun s t => heq ?_ },
    fun s x => ⟨fun h => heq h, fun h => h ▸ hl s⟩⟩
  · exact iwLim_of_eventually fun U => (key U).mono fun n ⟨K, hK⟩ => by simp [hK]
  · exact iwLim_congr (iwLim_mul (hl s) (hl t)) fun U => (key U).mono fun n ⟨K, hK⟩ => by simp [hK]
  · exact iwLim_of_eventually fun U => (key U).mono fun n ⟨K, hK⟩ => by simp [hK]
  · exact iwLim_congr (iwLim_add (hl s) (hl t)) fun U => (key U).mono fun n ⟨K, hK⟩ => by simp [hK]

end ArtinGaloisProofs.F8R_S
