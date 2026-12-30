import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.PolarParts.Main
noncomputable section
open Matrix NumberField Filter Topology
open ArtinSoluble.C.Rec (Disc)
namespace ArtinSoluble.Z.K.ResidueDiscCover
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] {X : CMTypeData k p} {n n' : Type} [Fintype n] [Fintype n']
  {𝔾 : Grp k p} {Y : CoverType 𝔾 X.ι X.Φ X.conn} {ev : AuxiliaryCoverData 𝔾}

theorem IsUnif.exists_presents [DecidableEq n] [Nonempty n] (h : IsUnif X Y ev) {Z : Set (n → Af k)} (hZ : X.IsFin Z) {φ}
    (hφ : IsSchwartz Z φ) (e) : ∃ S ⊆ Z, IsCompact S ∧ IsOpen S ∧ ∃ F ∈ X.stalk ⊤ Z, ∃ a, X.Presents Z S (X.frac φ e) F a ∧
      ∀ y ∈ Z ∩ zeroAt X.conn, frac X Y φ e y = ((-1) ^ dim k n * X.per e) • sym ev F a y := by
  obtain ⟨L, S, V, a, st, hS, hN⟩ := FrCM.exists_std hZ hφ.compact (FrCM.tsupport_subset hφ) (FrCM.periodic hφ)
  have φ0 (x) (hx : x ∉ S) : φ x = 0 := image_eq_zero_of_notMem_tsupport fun m => hx (hS m)
  obtain ⟨L', t', d, hd, rfl⟩ := st.nb
  have c : PolarPartNumerator.Ch X d.gen (X.tube d) := ⟨L', t', d, rfl, rfl⟩
  obtain ⟨a, rfl⟩ := Fr.lift (S := (· ∈ natAlg (X.M n) d.gen)) (X.ord n) fun i => (st.reg i).mem_natAlg st.tors
  obtain ⟨s₀, hs, li⟩ := st.simple
  obtain ⟨s, le, ds, on⟩ := PolarPartNumerator.exists_distinct s₀ L
  have ms (x) (hx : x ∈ s) := (Set.ext_iff.1 hs x).2 ⟨x, le hx, by simp⟩
  choose ζ z1 z2 using PolarPartNumerator.exists_zeta c st.tors st.aff
  obtain ⟨r, H, hr⟩ := ((PolarPartNumerator.disc h hZ st c hφ.const φ0 (fun j => e j.1 j.2) fun j => e j.1 (ComplexEmbedding.conjugate j.2.1)).and
    (eventually_ge_atTop (∑ j : n × X.Φ, e j.1 j.2 + 1))).exists
  obtain ⟨Φ, t, g, B, rΦ, rt, rg, rB, J⟩ := PolarPartNumerator.exists_data (a := a) st.aff st.tors ((X.ord n).surjective.forall.2 st.reg)
    (fun x hx => (st.zeros.le (ms x hx)).1) ds (X.ord n) (fun x hx => (X.ord n).surjective.forall.2 (st.zeros.le (ms x hx)).2)
    (fun x hx => (linearIndependent_equiv (X.ord n)).1 (li x (le hx))) ζ z1 (Function.extend (emb X.Φ) (φ ∘ X.co) 0) _
    (fun j => e j.1 (ComplexEmbedding.conjugate j.2.1)) hr
  have sp (l) (hl : X.co l ∈ S) : ∃ x ∈ s, ∃ b ∈ L, emb X.Φ l = x + b ∧ φ (X.co l) = Function.extend (emb X.Φ) (φ ∘ X.co) 0 x := by
    obtain ⟨x₀, h₀, m₀⟩ := hs.le ⟨l, hl, rfl⟩
    obtain ⟨x, hx, m⟩ := on x₀ h₀
    refine ⟨x, hx, _, sub_mem m₀ m, by simp, ?_⟩
    obtain ⟨x, -, rfl⟩ := ms x hx
    simpa [X.emb_injective.extend_apply] using hN (l - x) (by simpa using sub_mem m₀ m) (X.co x)
  replace H := fun y hy => H Φ t _ B rΦ rt rB (fun j => z2 j _ (rg j)) (fun l hl => by
    obtain ⟨x, hx, b, hb, e1, e2⟩ := sp l hl
    obtain ⟨j1, j2, j3, j4, -⟩ := J x hx b hb
    rw [e1, e2]; exact ⟨j1, j2, j3, j4⟩) y hy (hd hy.1) (Fr.fac fun j : n × X.Φ => e j.1 j.2)
  generalize (Fr.fac fun j : n × X.Φ => e j.1 j.2) • ((Φ * ∏ j, (g j + ζ j) ^ e j.1 (ComplexEmbedding.conjugate j.2.1)) * B.det) = F at H J
  refine ⟨S, st.subset, st.compact, st.isOpen, _, FrCM.mem_stalk t' hd F.2, _,
    ⟨st.nb.param_pow (fun i => (a _).2) st.param (∑ j : n × X.Φ, e j.1 j.2), L', t', d, F, _, hd,
      ⟨⟨L, st.tors, st.aff, fun i => (Fr.RegularSubalgebra _ st.aff).pow_mem (x := a (X.ord n i)) (st.reg i) _⟩, F.2, fun _ m => (st.zeros.le m).1,
        fun z hz m => st.zeros.ge ⟨hz, by simpa using m⟩, ?_, fun x hx => funext fun u => mul_eq_zero_of_left ?_ _⟩, rfl, rfl⟩, fun y hy => ?_⟩
  · rintro _ ⟨l, hl, rfl⟩
    obtain ⟨x, hx, b, hb, e1, e2⟩ := sp l hl
    have := (J x hx b hb).2.2.2.2
    rw [← e1, ← e2] at this
    refine (congrArg _ (funext fun u => ?_)).mp this
    rw [CMTypeData.frac, X.emb_injective.extend_apply, Finset.prod_mul_distrib, Function.comp_apply]; ring
  · by_cases hl : ∃ l, emb X.Φ l = x
    · obtain ⟨l, rfl⟩ := hl
      exact (X.emb_injective.extend_apply ..).trans (φ0 _ fun m => hx ⟨l, m, rfl⟩)
    · exact Function.extend_apply' _ _ _ hl
  · rw [← smul_right_inj (r := ∏ j : n × X.Φ, PolarPartNumerator.lam X j.2 ^ (e j.1 j.2 + 1)) (by simp [Finset.prod_eq_zero_iff, PolarPartNumerator.lam, PolarPartNumerator.b_ne, X.Ω_ne_zero]),
      smul_comm, H y hy, frac, smul_smul, smul_smul, smul_smul, PolarPartNumerator.per_eq]

end ArtinSoluble.Z.K.ResidueDiscCover
