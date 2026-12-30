import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ExactTest.PatchTermOffCycles
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ExactTest.CuspDecay
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ExactTest.ClosedFormTest

noncomputable section

namespace FormsAsCovers.Infinity.Exact
open Filter Topology Finset
open Polar (congruence Labels)
open Newton (Forms dom)
open Thom (scale)
open FormsAsCovers.Infinity.Norm (Setup Atlas Line jet Jet by₁ by₂ der hessianMatrix Dif)
open scoped ContDiff

variable {n m N : ℕ} {x : Point n} {δ y₀ : ℝ}

theorem summable_two : Summable fun i : ℕ => (((i : ℝ) + 2) ^ 2)⁻¹ := by
  simpa using (summable_nat_add_iff 2).2 (Real.summable_nat_pow_inv.2 one_lt_two)

theorem exists_jet_smul {h : Point n → ℂ} (s : ContDiff ℝ ∞ h) (x) : ∃ Λ : Jet n →+ Jet n, Continuous Λ ∧
    ∀ u, ContDiff ℝ ∞ u → jet (fun y => h y • u y) x = Λ (jet u x) := by
  have c (a : Idx n → ℂ) : Continuous (by₁ a) := LinearMap.continuous_of_finiteDimensional _
  refine ⟨.mk' (fun w => (h x • w.1, h x • w.2.1 + by₁ (der false · h x) w.1, h x • w.2.2.1 + by₁ (der true · h x) w.1,
    h x • w.2.2.2 + by₁ (der false · h x) w.2.2.1 + (by₂ (hessianMatrix h x) w.1 - by₁ (der true · h x) w.2.1))) fun v w => ?_, ?_, fun u t => ?_⟩
  · simp only [by₂, Prod.fst_add, Prod.snd_add, map_add, smul_add, sum_add_distrib, Prod.mk_add_mk, Prod.mk.injEq, true_and]
    exact ⟨by abel, by abel, by abel⟩
  · have := c (der false · h x); have := c (der true · h x)
    simp only [AddMonoidHom.mk', AddMonoidHom.coe_mk, ZeroHom.coe_mk, by₂]; fun_prop
  simp only [jet, Norm.D₁_eq, Norm.D₂_eq, Norm.Dif_Dif_smul s t, Norm.Dif_smul s t, AddMonoidHom.mk'_apply]

theorem hasSum_jets {ψ : ℕ → Point n → ℂ} {u : ℕ → Point n → ExteriorFockSpace (Idx n)} {I : ℕ} {w} (a : ∀ i, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (ψ i) y)
    (b : ∀ j, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (u j) y) (one : ∀ᶠ y in 𝓝 x, ∑ i ∈ range I, ψ i y = 1 ∧ ∀ i ≥ I, ψ i y = 0)
    (s : HasSum (fun j => jet (u j) x) w) : HasSum (fun a : ℕ × ℕ => jet (fun y => ψ a.1 y • u a.2 y) x) w := by
  choose h sh eh using fun i => exists_smooth (a i)
  choose v sv ev using fun j => exists_smooth (b j)
  choose Λ c e using fun i => exists_jet_smul (sh i) x
  have total (j) : ∑ i ∈ range I, Λ i (jet (u j) x) = jet (u j) x := by
    have this (k : ℕ) : ∑ i ∈ range k, Λ i (jet (v j) x) = jet (fun y => ∑ i ∈ range k, h i y • v j y) x := by
      induction k with
      | zero => exact Norm.jet_zero.symm
      | succ k ih =>
        simp only [sum_range_succ]; rw [ih, ← e k _ (sv j)]
        exact (Norm.jet_add (.sum fun i _ => (sh i).smul (sv j)) ((sh k).smul (sv j))).symm
    rw [Norm.jet_congr (ev j), this]
    refine Norm.jet_congr ?_
    filter_upwards [one, (range I).eventually_all.2 fun i _ => eh i] with y one e
    rw [← sum_smul, ← sum_congr rfl e, one.1, one_smul]
  have each (i) : HasSum (fun j => Λ i (jet (u j) x)) (Λ i w) := s.map (Λ i) (c i)
  rw [s.unique (by simpa only [total] using hasSum_sum (s := range I) fun i _ => each i)]
  refine (hasSum_sum (s := range I) (f := fun i (a : ℕ × ℕ) => if a.1 = i then Λ i (jet (u a.2) x) else 0) fun i _ =>
    ((Prod.mk_right_injective i).hasSum_iff fun a m => if_neg fun e => m ⟨a.2, Prod.ext e.symm rfl⟩).1 (by simpa [Function.comp_def] using each i)).congr_fun fun a => ?_
  rw [sum_ite_eq]; split_ifs with m
  · rw [Norm.jet_congr (ev a.2), ← e _ _ (sv _)]; exact Norm.jet_congr ((eh _).smul (ev _))
  · exact (Norm.jet_congr (w := 0) (one.mono fun y z => by simp [z.2 a.1 (by simpa using m)])).trans Norm.jet_zero

variable {P : Type} [Grand.Limit.Divisors P] {Y : Tests.Space P} {F : Setup Y}

theorem isGreen_harmonic {A : Atlas (m + 2) F.toFibre} {L : Labels (m + 2) P} {κ h ψ C Q} (crude : A.WeakAtlasBound y₀) (group : A.Γ = congruence _ N)
    (tiny : Tiny (m + 2) N δ) (pos : 0 < δ) (p : Partition (n := m + 2) N δ h ψ C Q) (l : Line F) (S : ℕ) : ∃ a, ∀ {D K} {U : ℕ → Forms (m + 2)} {β : ℂ → ℝ},
    (∀ i : ℕ, Ready A D L N κ δ (p.sized i).frame ((i + 2) ^ S)) → Thom.Inside A y₀ D → (∀ x ∈ A.points D, β =ᶠ[𝓝 (detAt x)] 1) → 0 < K →
    (∀ j, Falls N a K fun x => β (detAt x) * (coef (U j) x).re) → (∀ j, Falls N a K fun x => β (detAt x) * (coef (U j) x).im) →
    ∀ w : _ → Jet _, (∀ x ∈ dom _, HasSum (fun j => Thom.jetOf x ((scale j : ℂ) • Thom.harmonic (U j))) (w x)) → IsGreen A l D m w := by
  obtain ⟨E, bit⟩ := p.exists_bit
  obtain ⟨E₁, tip⟩ := weighs_volume_mul_cutoff (A := A) (L := L) (κ := κ) m l tiny pos E S
  obtain ⟨E₂, rest⟩ := weighs_rest crude group tiny pos l m E
  refine ⟨Q * (E₁ + E₂ + 2), fun {D K U β} ready ins one k re im w sum => ?_⟩
  have each {c} (f : Falls N (Q * (E₁ + E₂ + 2)) K c) (i j : ℕ) (t : ℂ) (le : ‖t‖ ≤ 1) :
      Weighs m A l D (volume (m + 1) t fun x => scale j * (c x * ψ i x) * cutoff x) ((((i : ℝ) + 2) ^ 2)⁻¹ * scale j * (2 * K)) := by
    have s := Thom.scale_pos j
    have two : (2 : ℝ) ≤ i + 2 := by simp
    have b := bit f k.le _ s.le i
    refine ((tip _ two (p.sized i) (ready i) (by positivity) b t le).add (rest _ two (p.sized i) (ready i).concave ins (by positivity) b t le)).congr
      (fun _ _ => .of_forall fun y => by simp only [Pi.add_apply, volume, ← add_smul]; congr 1; push_cast; ring) ?_
    grw [pow_le_pow_right₀ (one_le_two.trans two) (Nat.le_add_right E₁ E₂), pow_le_pow_right₀ (one_le_two.trans two) (Nat.le_add_left E₂ E₁)]
    exact le_of_eq (by field_simp; ring)
  have all (a : ℕ × ℕ) : Weighs m A l D (fun y => (ψ a.1 y : ℂ) • ((scale a.2 : ℂ) • Thom.harmonic (U a.2)) y) ((((a.1 : ℝ) + 2) ^ 2)⁻¹ * scale a.2 * (4 * K)) := by
    refine ((each (re a.2) a.1 a.2 1 (by simp)).add (each (im a.2) a.1 a.2 .I (by simp))).congr (fun x mem => ?_) (by linarith)
    filter_upwards [Polar.continuous_det.tendsto x (one x mem)] with y (e : β _ = 1)
    simp only [Pi.add_apply, volume, e, Thom.harmonic, Newton.Forms.smul_apply, Newton.mul_apply, smul_smul, ← add_smul]
    congr 1
    change _ = _ * (_ * (cutoff y * coef (U a.2) y))
    conv_rhs => rw [← Complex.re_add_im (coef _ y)]
    push_cast; ring
  choose G bound fades presents using all
  refine ⟨_, inferInstance, G, _, ⟨(ready 0).concave.le, fun _ => Norm.poly_mem _ _, bound, (summable_two.mul_of_nonneg Thom.hasSum_scale.summable
    (fun _ => by simp only [Pi.zero_apply]; positivity) fun j => (Thom.scale_pos j).le).mul_right _⟩, fades, fun x mem => ⟨_, (presents · x mem), Atlas.sums_of_hasSum ?_⟩⟩
  have hx : x ∈ dom _ := ⟨(A.ne mem.1).1, (A.ne mem.1).2.2⟩
  obtain ⟨R, two, s⟩ := exists_sized (h := Matrix.of x.1) hx.2.isUnit
  obtain ⟨I, -, late⟩ := p.late R two x 1 (one_mem _) (by simpa)
  refine hasSum_jets (ψ := fun i y => (ψ i y : ℂ)) (u := fun j => ⇑((scale j : ℂ) • Thom.harmonic (U j))) (I := I) (fun i => ?_)
    (fun j => eventually_of_mem (Newton.isOpen_dom.mem_nhds hx) (Newton.Forms.smooth _)) (late.mono fun _ e => mod_cast e) (by simpa only [Thom.jet_eq hx] using sum x hx)
  exact ((p.bit i).mild (max (i + 2) (max ‖x‖ R)) (le_max_left ..) x (by simp) (s.mono (by simp))).1.mono fun y s => Complex.ofRealCLM.contDiff.comp_contDiffAt y s

end FormsAsCovers.Infinity.Exact
