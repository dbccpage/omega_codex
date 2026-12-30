import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Fraction.GlobalPolarParts
noncomputable section
open Filter Topology Function Asymptotics
open scoped Matrix
namespace ArtinSoluble.Z.K.ResidueDiscCover.PolarPartNumerator
open Fr
variable {J : Type} [Fintype J] [DecidableEq J] {L : Submodule ℤ (J → ℂ)} {M U : Set (J → ℂ)} {x : J → ℂ}

theorem exists_pow_mat {R : Type} [CommRing R] {a w : J → R} (h : ∀ i, a i ∈ sp w) (e : J → ℕ) :
    ∃ C : Matrix J J R, C *ᵥ (fun j => w j ^ (e j + 1)) = a ^ (∑ j, e j + 1) := exists_mat fun i => by
  obtain ⟨c, hc⟩ := mem_spanRange_iff.1 (h i)
  rw [Pi.pow_apply, ← hc]
  induction (Finset.univ : Finset J) using Finset.cons_induction with
  | empty => simp
  | cons j s _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact Ideal.add_pow_mem_of_pow_mem_of_le (m := e j + 1) _
      (by rw [mul_pow]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)) ih (by omega)

theorem pol_det {a : J → Og x} (p : (Fr.co x).Par a) {e : J → ℕ} {C : Matrix J J (Og x)}
    (hC : C *ᵥ (fun j => (Fr.co x).w j ^ (e j + 1)) = a) : Pol (fac e • C.det) a fun u => ∏ j, u j ^ e j := by
  obtain ⟨N, le⟩ := Finite.exists_le e
  refine ⟨p, fun u => ?_⟩
  rw [smul_mul_assoc, map_smul, mul_comm, p.transform hC,
    (Fr.co x).res_eq (C := .diagonal fun j => (Fr.co x).w j ^ (N - e j)) (r := N)
      (funext fun j => by simp [Matrix.mulVec_diagonal, ← pow_add, ← add_assoc, le]), Matrix.det_diagonal, mul_comm]
  exact (top_exp le u).symm

def Jet (N : ℕ) (x : J → ℂ) (G g : (J → ℂ) → ℂ) : Prop := (fun z => G (x + z) - g z) =O[𝓝 0] (‖·‖ ^ N)

theorem jet_of_mem {a : J → AnalyticAtSubalgebra x} (z : ∀ j, (a j).1 x = 0) {N : ℕ} {F G : AnalyticAtSubalgebra x} (h : gm F - gm G ∈ sp ((gm ∘ a) ^ N)) :
    Jet N x F fun z => G.1 (x + z) := by
  obtain ⟨c, k⟩ := gm_surj.comp_left.exists.1 (mem_spanRange_iff.1 h)
  replace k := gm_eq.1 (show gm (∑ j, c j * a j ^ N) = gm (F - G) by simpa using k)
  have : (fun z => F.1 z - G.1 z) =O[𝓝 x] (‖· - x‖ ^ N) := by
    refine IsBigO.congr' (f₁ := fun z => ∑ j, (c j).1 z * (a j).1 z ^ N) (.fun_sum fun j _ => ?_) (k.mono fun z k => by simpa using k) .rfl
    simpa [z] using ((an (c j)).continuousAt.tendsto.isBigO_one ℝ).mul ((an (a j)).differentiableAt.isBigO_sub.norm_right.pow N)
  simpa [Jet, comp_def] using this.comp_tendsto (map_add_left_nhds_zero x).le

theorem exists_distinct (s : Finset (J → ℂ)) (L : Submodule ℤ (J → ℂ)) :
    ∃ t ⊆ s, (∀ x ∈ t, ∀ y ∈ t, x - y ∈ L → x = y) ∧ ∀ x ∈ s, ∃ y ∈ t, y - x ∈ L := by
  obtain ⟨t, le, b⟩ := Set.exists_subset_bijOn (s : Set _) L.mkQ
  lift t to Finset (J → ℂ) using s.finite_toSet.subset le
  simp only [← Submodule.Quotient.eq]
  exact ⟨t, le, fun _ h _ k => b.injOn h k, fun x hx => b.surjOn ⟨x, hx, rfl⟩⟩

variable (h : IsAff L U) (hM : tors L = M) {a : J → natAlg M U} (ra : ∀ j, IsReg L U (a j)) {s : Finset (J → ℂ)} (hs : ∀ x ∈ s, x ∈ U)
  (ds : ∀ x ∈ s, ∀ y ∈ s, x - y ∈ L → x = y)
include h hM ra hs ds

theorem exists_approx (eq : ∀ x : s, sp (gr h (hs x x.2) ∘ a) = sp (Fr.co x.1).w) (N : ℕ) (g : ∀ x : s, Og x.1) :
    ∃ G ∈ RegularSubalgebra M h, ∀ x : s, g x - gr h (hs x x.2) G ∈ sp ((gr h (hs x x.2) ∘ a) ^ N) := by
  classical
  let f : RegularSubalgebra M h →+* ∀ x : s, Og x.1 := RingHom.pi fun x => ((gr h (hs x x.2)).comp (RegularSubalgebra _ h).val).toRingHom
  obtain ⟨G, m⟩ := Fr.dense f (fun j => ⟨a j, ra j⟩) (fun g => by
    choose c hc using fun x => (Fr.co _).had (g x)
    obtain ⟨G, r, hG⟩ := h.jets s hs ds (fun x _ => if m : x ∈ s then c ⟨x, m⟩ else 0) (fun _ _ => analyticAt_const) 1
    have : ∀ x : s, g x - gr h (hs x x.2) ⟨G, r.mem_natAlg hM⟩ ∈ sp (gr h (hs x x.2) ∘ a) := fun x => by
      have k : G x = c x := by simpa [sub_eq_zero] using (hG x x.2).eq_zero_imp.self_of_nhds
      rw [eq, ← sub_sub_sub_cancel_right _ _ (G x • 1)]
      exact sub_mem (k ▸ hc x) (mem_spanRange_iff.2 ⟨_, (Fr.hadamard (toAnalyticGerm h (hs x x.2) ⟨G, r.mem_natAlg hM⟩)).choose_spec.2⟩)
    choose c hc using fun x => mem_spanRange_iff.1 (this x)
    exact ⟨⟨⟨G, r.mem_natAlg hM⟩, r⟩, mem_spanRange_iff.2 ⟨fun j x => c x j, funext fun x => (Finset.sum_apply ..).trans (hc x)⟩⟩) N g
  exact ⟨G, G.2, fun x => map_mem_of_mem_spanRange (I := sp ((gr h (hs x x.2) ∘ a) ^ N)) (F := g - f G) (Pi.evalAlgHom ℂ _ x)
    (fun j => Ideal.subset_span ⟨j, by simp [f]⟩) m⟩

theorem exists_data {d : ℕ} (o : Fin d ≃ J) (z : ∀ x ∈ s, ∀ j, (a j).1 x = 0) (li : ∀ x ∈ s, LinearIndependent ℂ fun j => fderiv ℂ (a j).1 x)
    (ζ : J → natAlg M U) (hζ : ∀ j, ∀ z ∈ U, ∀ l ∈ L, (ζ j).1 (z + l) = (ζ j).1 z + star (l j))
    (φ : (J → ℂ) → ℂ) (e e' : J → ℕ) {N : ℕ} (hN : ∑ j, e j + 1 ≤ N) :
    ∃ (Φ : natAlg M U) (t g : J → natAlg M U) (B : Matrix J J (natAlg M U)), Φ ∈ RegularSubalgebra M h ∧ (∀ j, t j ∈ RegularSubalgebra M h) ∧ (∀ j, g j ∈ RegularSubalgebra M h) ∧
      (∀ i j, B i j ∈ RegularSubalgebra M h) ∧ ∀ x ∈ s, ∀ l ∈ L, Jet N (x + l) Φ (fun _ => φ x) ∧ (∀ j, Jet N (x + l) (t j) (· j)) ∧
      (∀ j, Jet N (x + l) (g j + ζ j).1 fun _ => star ((x + l) j)) ∧
      (∀ i, Jet N (x + l) (a i ^ (∑ j, e j + 1) - ∑ j, B i j * t j ^ (e j + 1)).1 fun _ => 0) ∧
      Polar o (fac e • ((Φ * ∏ j, (g j + ζ j) ^ e' j) * B.det)).1 (fun i => (a (o i)).1 ^ (∑ j, e j + 1)) (x + l)
        fun u => (φ x * ∏ j, star ((x + l) j) ^ e' j) * ∏ j, u j ^ e j := by
  have eq : ∀ x : s, sp (gr h (hs x x.2) ∘ a) = sp (Fr.co x.1).w := fun x => sp_eq (a := toAnalyticGerm h (hs x x.2) ∘ a) (z x x.2) (li x x.2)
  choose C hC using fun x => exists_pow_mat (fun i => (eq x).le (mem_spanRange_self _ i)) e
  generalize ∑ j, e j + 1 = R at *
  choose T rT hT using exists_approx h hM ra hs ds eq N
  refine ⟨T fun x => algebraMap ℂ _ (φ x), fun j => T fun x => (Fr.co x.1).w j,
    fun j => T fun x => algebraMap ℂ _ (star (x.1 j)) - gr h (hs x x.2) (ζ j), .of fun i j => T (C · i j),
    rT _, fun _ => rT _, fun _ => rT _, fun _ _ => rT _, fun x hx l hl => ?_⟩
  lift x to s using hx
  have q1 (g) := (Ideal.Quotient.eq.2 (hT g x)).symm
  have jet (G : natAlg M U) (F : AnalyticAtSubalgebra x.1) (g) (k : Ideal.Quotient.mk (sp ((gr h (hs x x.2) ∘ a) ^ N)) (gr h (hs x x.2) G) = Ideal.Quotient.mk _ (gm F))
      (e : ∀ z ∈ U, G.1 z - F.1 z = G.1 (z + l) - g (z - x.1)) : Jet N (x.1 + l) G g :=
    IsBigO.congr' (jet_of_mem (a := toAnalyticGerm h (hs x x.2) ∘ a) (F := toAnalyticGerm h (hs x x.2) G) (z x x.2) (Ideal.Quotient.eq.1 k))
      ((Tendsto.eventually (map_add_left_nhds_zero x.1).le (h.isOpen.eventually_mem (hs x x.2))).mono fun z hz =>
        (e _ hz).trans (by simp [add_right_comm x.1 z])) .rfl
  have per (g z) (hz : z ∈ U) : (T g).1 (z + l) = (T g).1 z := IsReg.periodic (rT g) hl hz ((h.add_mem_iff hl).2 hz)
  refine ⟨jet _ (algebraMap ℂ _ (φ x)) _ (by rw [q1, gm.commutes]) fun z hz => by simp [per _ z hz],
    fun j => jet _ (W x.1 j) _ (q1 _) fun z hz => by simp [per _ z hz],
    fun j => jet _ (algebraMap ℂ _ (star (x.1 j))) _ (by simp only [map_add, q1, map_sub, sub_add_cancel, gm.commutes])
      fun z hz => by simp [per _ z hz, hζ j z hz l hl]; ring,
    fun i => jet _ 0 _ ?_ fun z hz => by simp [per _ z hz, (ra i).periodic hl hz ((h.add_mem_iff hl).2 hz)], ?_⟩
  · have := congrArg (Ideal.Quotient.mk (sp ((gr h (hs x x.2) ∘ a) ^ N))) (congrFun (hC x) i).symm
    simpa [q1, sub_eq_zero, Matrix.mulVec, dotProduct] using this
  obtain ⟨t, t1, t2, t3⟩ := exists_tr M o h (hs x x.2) hl
  refine (t3 _ (a ^ R) _ fun j => (RegularSubalgebra _ h).pow_mem (ra j) R).2 ?_
  rw [show gr h (hs x x.2) ∘ (a ^ R) = (gr h (hs x x.2) ∘ a) ^ R by ext; simp]
  have p : (Fr.co x.1).Par (gr h (hs x x.2) ∘ a) := exists_pow fun j => Ideal.le_radical ((eq x).ge (mem_spanRange_self _ j))
  refine (pol_det (p.pow R) (hC x)).congr _ (Ideal.Quotient.eq.1 ?_)
  have le : sp ((gr h (hs x x.2) ∘ a) ^ N) ≤ sp ((gr h (hs x x.2) ∘ a) ^ R) :=
    spanRange_le fun j => Ideal.pow_mem_of_pow_mem _ (mem_spanRange_self ((gr h (hs x x.2) ∘ a) ^ R) j) hN
  have q2 (g) := (Ideal.Quotient.eq.2 (le (hT g x))).symm
  simp only [map_mul, map_prod, map_pow, map_add, map_sum, map_intCast, Matrix.det_apply', Matrix.of_apply, t.commutes, t1 _ (rT _),
    fun j => t2 (ζ j) _ fun z hz => hζ j z hz l hl, q2, Algebra.smul_def, map_sub, ← add_assoc, sub_add_cancel, Pi.add_apply, star_add]
  exact mul_left_comm ..

end ArtinSoluble.Z.K.ResidueDiscCover.PolarPartNumerator
