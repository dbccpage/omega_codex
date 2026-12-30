import Gln.AnabelianGeometry.Foundations.RepresentationTheory.TraceDivisibility.CoefficientAlgebra
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.TraceDivisibilityCharacters.KOfC
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (dg : (n : ℕ+) → G →* Multiplicative (ZMod n))
def HasProfiniteDegree (g : G) (n : ℕ) : Prop := ∀ m, dg m g = Multiplicative.ofAdd (n : ZMod m)
omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem HasProfiniteDegree.mul {g h : G} {a b : ℕ} (h1 : HasProfiniteDegree dg g a) (h2 : HasProfiniteDegree dg h b) : HasProfiniteDegree dg (g * h) (a + b) := fun m => by
  rw [map_mul, h1, h2]; push_cast; rfl
omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem HasProfiniteDegree.pow {g : G} {a : ℕ} (h1 : HasProfiniteDegree dg g a) (k : ℕ) : HasProfiniteDegree dg (g ^ k) (a * k) := fun m => by
  rw [map_pow, h1, ← ofAdd_nsmul]; simp [mul_comm]

theorem exists_character_eq_pow_profiniteDegree (hO : ∀ n, IsOpen ((dg n).ker : Set G)) (hD : Dense {g | ∃ n, HasProfiniteDegree dg g n}) (u : PadicAlgCl p) (hu : ‖u‖ = 1)
    (hK : ∀ ε > 0, ∃ M, 1 ≤ M ∧ ‖u ^ M - 1‖ ≤ ε) : ∃ χ : G →* (PadicAlgCl p)ˣ,
    (fun g => (χ g : PadicAlgCl p)) ∈ ContinuousCoefficientAlgebra p {g | HasProfiniteDegree dg g 0} ∧ (∀ g n, HasProfiniteDegree dg g n → χ g = u ^ n) ∧
    ∀ g (M : ℕ+) (n : ℕ), u ^ (M : ℕ) = 1 → dg M g = Multiplicative.ofAdd (n : ZMod M) → χ g = u ^ n := by
  have hL := fun n => lc (dg n) (hO n)
  have ex := proj (cpt _ (fd1 u)) (P := fun g y => ∀ (M : ℕ+) (n : ℕ), dg M g = Multiplicative.ofAdd (n : ZMod M) →
    ‖y - u ^ n‖ ≤ ‖u ^ (M : ℕ) - 1‖) (by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun M => isClosed_iInter fun n => ?_
      refine isClosed_imp (((hL M).isOpen_fiber _).preimage continuous_fst) (isClosed_le (by fun_prop) (by fun_prop))) hD (by
      rintro g ⟨n, hn⟩
      refine ⟨u ^ n, ⟨pow_mem (IntermediateField.mem_adjoin_simple_self _ u) n, by simp [hu]⟩, fun M n' h => pw2 u hu M _ _ ?_⟩
      rw [hn] at h; exact h)
  choose y hy hP using ex
  have hdeg : ∀ g n, HasProfiniteDegree dg g n → y g = u ^ n := fun g n h => by
    rw [← sub_eq_zero, ← norm_le_zero_iff]
    refine le_of_forall_pos_le_add fun ε he => ?_
    obtain ⟨M, h1, h2⟩ := hK ε he
    rw [zero_add]
    exact (hP g ⟨M, h1⟩ n (h _)).trans h2
  have hc : Continuous y := by
    rw [Metric.continuous_iff']
    intro g ε he
    obtain ⟨M, h1, h2⟩ := hK (ε / 3) (by positivity)
    filter_upwards [(hL ⟨M, h1⟩).eventually_eq g] with x hx
    have e : dg ⟨M, h1⟩ g = Multiplicative.ofAdd (((dg ⟨M, h1⟩ g).toAdd.val : ℕ) : ZMod _) := by
      have : NeZero M := ⟨by omega⟩
      exact congrArg Multiplicative.ofAdd (ZMod.natCast_zmod_val (n := M) _).symm
    have a := (hP g _ _ e).trans h2
    have b := (hP x _ _ (hx.trans e)).trans h2
    rw [← dist_eq_norm] at a b
    have := dist_triangle_right (y x) (y g) (u ^ (dg ⟨M, h1⟩ g).toAdd.val)
    linarith
  have h1 : HasProfiniteDegree dg 1 0 := fun m => by simp
  have hm : (fun z : G × G => y (z.1 * z.2)) = fun z => y z.1 * y z.2 :=
    Continuous.ext_on (hD.prod hD) (by fun_prop) (by fun_prop) (by
      rintro ⟨g, h⟩ ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      simp only [hdeg _ _ ha, hdeg _ _ hb, hdeg _ _ (ha.mul dg hb), pow_add])
  let f : G →* PadicAlgCl p := { toFun := y, map_one' := by simp [hdeg _ _ h1], map_mul' := fun g h => congrFun hm (g, h) }
  refine ⟨f.toHomUnits, ⟨hc, ⟨_, fd1 u, fun g => (hy g).1⟩, fun g hg => ?_⟩, hdeg, fun g M n h h' => ?_⟩
  · exact (hdeg _ _ hg).trans (hdeg _ _ h1).symm
  · have := hP g M n h'
    rw [h, sub_self, norm_zero, norm_le_zero_iff, sub_eq_zero] at this
    exact this

structure IsChi (χ : (PadicAlgCl p)ˣ → G →* (PadicAlgCl p)ˣ) : Prop where
  mem : ∀ u, ‖u.1‖ = 1 → (fun g => (χ u g : PadicAlgCl p)) ∈ ContinuousCoefficientAlgebra p {g | HasProfiniteDegree dg g 0}
  deg : ∀ u, ‖u.1‖ = 1 → ∀ g n, HasProfiniteDegree dg g n → χ u g = u ^ n
  tor : ∀ u, ‖u.1‖ = 1 → ∀ g (M : ℕ+) (n : ℕ), u ^ (M : ℕ) = 1 → dg M g = Multiplicative.ofAdd (n : ZMod M) → χ u g = u ^ n
  mul : ∀ u v, ‖u.1‖ = 1 → ‖v.1‖ = 1 → ∀ g, χ (u * v) g = χ u g * χ v g
  one : ∀ g, χ 1 g = 1

theorem chi (hO : ∀ n, IsOpen ((dg n).ker : Set G)) (hD : Dense {g | ∃ n, HasProfiniteDegree dg g n})
    (hK : ∀ u : (PadicAlgCl p)ˣ, ‖u.1‖ = 1 → ∀ ε > 0, ∃ M, 1 ≤ M ∧ ‖u.1 ^ M - 1‖ ≤ ε) : ∃ χ, IsChi (p := p) dg χ := by
  choose! χ a b c using fun (u : (PadicAlgCl p)ˣ) (hu : ‖u.1‖ = 1) => exists_character_eq_pow_profiniteDegree dg hO hD u.1 hu (hK u hu)
  refine ⟨χ, a, fun u hu g n h => Units.ext (b u hu g n h), fun u hu g M n h h' => Units.ext (c u hu g M n
    (by rw [← Units.val_pow_eq_pow_val, h]; rfl) h'), fun u v hu hv g => Units.ext ?_, fun g => Units.ext ?_⟩
  · have huv : ‖(u * v).1‖ = 1 := by simp [hu, hv]
    refine congrFun (Continuous.ext_on hD (a _ huv).1 ((a u hu).1.mul (a v hv).1) ?_) g
    rintro g ⟨n, hn⟩
    simp [b _ huv g n hn, b _ hu g n hn, b _ hv g n hn, mul_pow]
  · simpa using c 1 (by simp) g 1 0 (by simp) (Subsingleton.elim (α := Multiplicative (ZMod 1)) _ _)

theorem compat (hO : ∀ n, IsOpen ((dg n).ker : Set G)) (hD : Dense {g | ∃ n, HasProfiniteDegree dg g n}) (a b : ℕ+) (h : (a : ℕ) ∣ b) (g : G) (n : ℕ)
    (hg : dg b g = Multiplicative.ofAdd (n : ZMod b)) : dg a g = Multiplicative.ofAdd (n : ZMod a) := by
  have hc := (((lc _ (hO a)).prodMk (lc _ (hO b))).comp
    fun z => z.1 = Multiplicative.ofAdd (ZMod.castHom h (ZMod a) z.2.toAdd)).isClosed_fiber True
  have := hc.closure_subset_iff.mpr (by rintro g ⟨n, hn⟩; simp [hn a, hn b, ZMod.cast_natCast h]) (hD g)
  simpa [hg, ZMod.cast_natCast h] using this

theorem inter [CompactSpace G] (hO : ∀ n, IsOpen ((dg n).ker : Set G)) (hD : Dense {g | ∃ n, HasProfiniteDegree dg g n}) (C : Set G) (hC : IsClosed C)
    (n : ℕ) (h : ∀ m, ∃ g ∈ C, dg m g = Multiplicative.ofAdd (n : ZMod m)) : ∃ g ∈ C, HasProfiniteDegree dg g n := by
  have hc := fun m => hC.inter ((lc _ (hO m)).isClosed_fiber (Multiplicative.ofAdd (n : ZMod m)))
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    (fun m => C ∩ {x | dg m x = Multiplicative.ofAdd (n : ZMod m)})
    (fun a b => ⟨a * b, fun g hg => ⟨hg.1, compat dg hO hD a _ (by simp) g n hg.2⟩,
      fun g hg => ⟨hg.1, compat dg hO hD b _ (by simp) g n hg.2⟩⟩) h (fun m => (hc m).isCompact) hc
  rw [Set.mem_iInter] at hg
  exact ⟨g, (hg 1).1, fun m => (hg m).2⟩

theorem gen [CompactSpace G] (hO : ∀ n, IsOpen ((dg n).ker : Set G)) (hD : Dense {g | ∃ n, HasProfiniteDegree dg g n})
    (hS : ∀ n, Function.Surjective (dg n)) :
    ∃ F, HasProfiniteDegree dg F 1 ∧ ((⨅ n, (dg n).ker) ⊔ Subgroup.zpowers F).topologicalClosure = ⊤ := by
  obtain ⟨F, -, hF⟩ := inter dg hO hD Set.univ isClosed_univ 1 fun m => by simpa using hS m _
  refine ⟨F, hF, ?_⟩
  set H := ((⨅ n, (dg n).ker) ⊔ Subgroup.zpowers F).topologicalClosure
  have hle := Subgroup.le_topologicalClosure ((⨅ n, (dg n).ker) ⊔ Subgroup.zpowers F)
  rw [eq_top_iff]
  intro g _
  obtain ⟨x, h1, h2⟩ := inter dg hO hD ((fun x => g * x) ⁻¹' H)
    ((Subgroup.isClosed_topologicalClosure _).preimage (by fun_prop)) 0 fun m =>
      ⟨g⁻¹ * F ^ (dg m g).toAdd.val, by
        simpa using hle (Subgroup.mem_sup_right (Subgroup.npow_mem_zpowers F _)), by
        rw [map_mul, hF.pow dg]; simp⟩
  have : x ∈ H := hle (Subgroup.mem_sup_left (Subgroup.mem_iInf.mpr fun m => by simpa using h2 m))
  exact (H.mul_mem_cancel_right this).mp h1
end PadicSections.G.FunctionFieldLanglands.TraceDivisibilityCharacters.KOfC
