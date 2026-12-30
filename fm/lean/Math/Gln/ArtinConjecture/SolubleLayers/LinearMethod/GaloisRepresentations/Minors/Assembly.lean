import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Minors.KuriharaIdeal
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Minors.LayerIdentity
namespace ArtinSoluble.L.Rep.Minors
open R hiding Setting
open Iwasawa R.Divides
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {S : Set (Place p)} [IsFiniteZpModule p (Cl D.K.toSubgroup S)] {A B : Type} [CommRing A] [CommRing B]
  {θ : System D.K.toSubgroup A}

theorem finite_euler (h : θ.NormRel D.pR) (hS : IsPrimeSet D.K S) (U : OpenSubgroup (Cl D.K.toSubgroup S)) :
    ∃ E : Set (Level A U), E.Finite ∧ ∀ w ∈ S \ D.pR, ∀ φ, proj U (θ.euler S w φ) ∈ E := by
  refine ⟨_, (System.finite_out hS).image2 (fun v g => (θ.H v.out).aeval (MonoidAlgebra.of A (_ ⧸ U.toSubgroup) g)) Set.finite_univ,
    fun w hw φ => ?_⟩
  obtain ⟨g, hg, e⟩ := (System.mem_prime_iff (K := D.K.toSubgroup) (w := w)).2 (Quotient.out_eq _)
  refine ⟨⟦w⟧, (Set.mem_of_eq_of_mem e.symm (hS.stable g hg w hw.1) :), cl D.K S φ, trivial, ?_⟩
  simp only [← e, h.H_smul w hw.2 g hg, System.euler, ← Polynomial.aeval_algHom_apply]
  rfl

theorem exists_common {ι : Type} [Finite ι] [Algebra A B] (T : Submonoid A) (I : ι → Ideal B) (v : ι → B) :
    ∃ t ∈ T, ∀ i, (∃ s ∈ T, s • v i ∈ I i) → t • v i ∈ I i := by
  classical
  have := Fintype.ofFinite ι
  choose s h k using fun i : {i // ∃ s ∈ T, s • v i ∈ I i} => i.2
  refine ⟨∏ i, s i, prod_mem fun i _ => h i, fun i e => ?_⟩
  rw [Fintype.prod_eq_prod_compl_mul ⟨i, e⟩, mul_smul]
  exact (I i).smul_of_tower_mem _ (k ⟨i, e⟩)

theorem KuriharaNumerators.minors [IsNoetherianRing A] [IsNoetherianRing B] [PComplete p A] [PComplete p B] [IsDomain B] {r : Reduction A B} {x : Ideal B}
    [x.IsPrime] {Q d} (h : KuriharaNumerators (S := S) (Q := Q) r.π θ x d) (gr : Grade (x.comap (aug _ _)) fun J => mapCoeff _ r.π (d J))
    (hθ : θ.NormRel D.pR) {F : SafeModules D.toR (r.O ⊥)} {σ Z} (a : Layers.Atlas ⊥ ⊤ Q σ F.family Z) (hq : ∀ q ∈ Q, σ.simple q)
    (hσ : σ.Al = σ.Al₀) (hsp : ∀ {L : D.Layer}, Inside S L → L.Splits Q) (hS : D.IsLarge S) (hc : D.CStable S) {b}
    (H : ∀ {L : D.Layer} {V : OpenSubgroup (Cl D.K.toSubgroup S)}, Inside S L → L.Safe → (∀ g : D.GK, ↑g ∈ L.U → toCl _ S g ∈ V) →
      ∀ d, θ.IsKurihara S (fun q : Q => q.1.toMarked) ((proj V).toRingHom.comp (mapCoeff _ (algebraMap _ (r.O ⊥)))) d →
      ∀ M : Matrix Q _ (r.O ⊥), (∀ v ∈ F.mod L Q, M.mulVec v = 0) → ∀ I J, d I * minor b V M J = d J * minor b V M I)
    (n m : ℕ) (U : OpenSubgroup (Cl D.K.toSubgroup S)) :
    ∃ m' ≥ m, ∃ L : D.Layer, L.Admissible n ∧ Inside S L ∧ (∀ g : D.GK, ↑g ∈ L.U → toCl _ S g ∈ U) ∧
      ∀ [Fintype (D.GK ⧸ L.sub)] (z : Q → _), (∀ k, Annihilates (F.family.bundle r.u) L.sub Q m' (z k)) → ∃ t, r.π t ∉ x ∧
        t • minor b U (ofRows (L := L) z) ∅ ∈ Ideal.span {proj U (θ.meas S), algebraMap _ _ (r.u ^ m)} ∧
        ∀ w ∈ S \ D.pR, (∀ g ∈ w.I, cl D.K S g ∈ U) → ∀ φ, w.IsFrob D.K φ → ∀ J,
          t • minor b U (ofRows (L := L) z) J ∈ Ideal.span {proj U (θ.euler S w φ), algebraMap _ _ (r.u ^ m)} := by
  obtain ⟨m', hm, V, le, K⟩ := gr.level m U r σ.dvd
  have := D.zpFinite_T hS.toIsPrimeSet
  obtain ⟨L, hL, -, -, hV, hin⟩ := exists_admissible hS.toIsGoodModulus hc (fun _ hw hp _ => hS.eq_one_of_mem_inertia_of_toT_eq_one hc hw hp) n V
  have hU (g k) := le (hV g k)
  refine ⟨m', hm.le, L, hL, hin, hU, fun z hz => ?_⟩
  choose v hv using R.Divides.Minors.exists_minor S b (L := L) z
  specialize K v fun I J => by
    rw [small, Ideal.mem_comap, Ideal.mem_span_singleton, map_sub, map_mul, map_mul, hv I V hV, hv J V hV]
    refine R.Divides.Minors.identity a hq (fun k => hσ ▸ σ.all le_top k) hsp hS hc (fun {M W} h1 h2 h3 Y hY => ?_) hin hV (by omega) hz
    have := pComplete_O r ⊥ σ.dvd
    obtain ⟨k, e, hk, he⟩ := h.kurihara₂ _ ((proj W).toRingHom.comp (mapCoeff _ (algebraMap A (r.O ⊥)))) fun s hs =>
      IsUnit.map (proj W) ((Iwasawa.isUnit_iff (p := p) (mapCoeff _ (algebraMap A (r.O ⊥)) s)).2 (by
        rw [aug_mapCoeff]; exact r.isUnit_algebraMap ⊥ fun k => hs (bot_le (a := x) k)))
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at he
    rw [he, he, mul_assoc, mul_assoc, H h1 h2 h3 k hk Y hY]
  obtain ⟨E, fin, hE⟩ := finite_euler hθ hS.toIsPrimeSet U
  have := (fin.insert (proj U (θ.meas S))).to_subtype
  obtain ⟨t, ht, all⟩ := exists_common (ι := ↥(insert (proj U (θ.meas S)) E) × Finset Q) (x.comap r.π).primeCompl
    (fun i => .span {i.1.1, algebraMap A _ (r.u ^ m)}) fun i => proj U (v i.2)
  simp only [← hv _ U hU]
  have key (a) (ha : a ∈ insert (proj U (θ.meas S)) E) (J)
      (h : ∃ s, r.π (aug A _ s) ∉ x ∧ s * d J ∈ (Ideal.span {a, algebraMap A _ (r.u ^ m)}).comap (proj U)) :
      t • proj U (v J) ∈ Ideal.span {a, algebraMap A _ (r.u ^ m)} := h.elim fun s k => all (⟨a, ha⟩, J) (K J a s k.1 k.2)
  refine ⟨t, ht, key _ (.inl rfl) _ (h.empty _ (Ideal.subset_span (.inl rfl))), fun w hw hI φ hφ J => key _ (.inr (hE w hw φ)) _ ?_⟩
  have hd := hS.deep w hw.1 fun k => hw.2 (.inl k)
  obtain ⟨q, rfl, hq⟩ := hd.1.exists_marked D.K
  exact h.euler ⟨q.w, q.τ, φ⟩ ⟨⟨hd.1, hq.isTau, hφ⟩, hd⟩ hw _
    (Ideal.ker_le_comap _ ((ker_proj (p := p) U).ge (of_sub_one_mem_augIdeal (hI _ hq.isTau.1.1)))) (Ideal.subset_span (.inl rfl)) J

end ArtinSoluble.L.Rep.Minors
