import Gln.ArtinConjecture.AllFields.GaloisPoints.Semicontinuity
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
import Gln.ArtinConjecture.AllFields.GaloisPoints.Representability
import Gln.ArtinConjecture.AllFields.GaloisPoints.GroupIdentities
import Gln.ArtinConjecture.AllFields.GaloisPoints.DimensionByDerivations
noncomputable section
namespace ArtinAllFields.Gal
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S T : F.Lev} {z : Point (Y n b S)} {J : Finset F.Prime} {v : F.Prime}

theorem Point.isPt (z : Point (Y n b S)) : IsPt b S (Y n b S) z.pt :=
  (isLocPt_universalPoint n b S).toIsPt.map (.id _) le_rfl z.f fun _ => rfl
theorem I0_le_iff : I0 n b S ≤ z.ker ↔ (p : Y n b S) ∈ z.ker ∧ z.pt.t = 0 := by
  simp [fibre, Ideal.span_le, Set.insert_subset_iff, Set.range_subset_iff, funext_iff, Point.pt]
theorem p_mem_I0 : (p : Y n b S) ∈ I0 n b S := Ideal.subset_span (.inl rfl)
theorem I0_le_at (h : S ≤ T) : I0 n b T ≤ (z.at h).ker ↔ I0 n b S ≤ z.ker := by
  rw [I0_le_iff, I0_le_iff, Point.pt_at, Point.ker_comap, Ideal.mem_comap, map_natCast]; rfl
theorem rootIdeal_le_max (α : Root F n) : (upt n b S).rootIdeal α ≤ maximalIdeal _ := by
  have this (g i l) : residue _ (((upt n b S).loc α.v g).y i l) = (1 : Mat n _) i l := by
    have u := ((isLocPt_universalPoint n b S).map (residue _)).uni α.v
    have e := (upt n b S).loc_map (residue _) α.v g
    rw [Univ.universalPoint_map_residue] at u e
    exact congrArg (·.y i l) (e.symm.trans (u.uconj_one _))
  refine Ideal.span_le.2 ?_
  rintro _ (⟨g, -, rfl⟩ | ⟨g, -, rfl⟩) <;> refine (residue_eq_zero_iff _).1 ?_
  · simp [GPt.δ, this]
  · exact (this ..).trans (Matrix.one_apply_ne (by unfold Root.i Root.k; split_ifs <;> simp [Fin.ext_iff]))
theorem Ok.mono (h : Ok n b S) (l : S ≤ T) (hT : T.IsDeep) : Ok n b T := by
  refine ⟨h.base, hT, fun η m H => h.l1 η ?_ fun w s => H w (l s)⟩
  rw [Fld.Lev.mem_homs_zmod] at m ⊢
  refine ⟨m.1, m.2.1, fun w s g i => ?_⟩
  by_cases t : w ∈ T
  exacts [H w t ((hT w t).resolve_left fun a => s (S.isLevel.2 a)) g (w.I_le_D i), m.2.2 w t g i]
theorem eventually_ok_of_isBase (h : F.IsBase (n + 1) b.A) : ∀ᶠ T in big F, Ok n b T :=
  (eventually_deep.and eventually_L1).mono fun _ a => ⟨h, a.1, a.2⟩

theorem openOn_spans : OpenOn ⊥ fun z : Point (Y n b S) => z.pt.Spans :=
  Univ.open_congr (Univ.open_span ((fun g => ((upt n b S).x g).y) '' {g | F.ε g = 1})) fun z _ => by rw [Set.image_image]; rfl
theorem Univ.regular_mem (h0 : I0 n b S ≤ z.ker) (h : z.pt.Spans) {U : Set F.G} (o : IsOpen U) {g} (m : g ∈ U) (e : F.ε g = 1) :
    ∃ g ∈ U, (Function.Injective fun i => z.pt.χ i g) ∧ F.ε g = 1 := by
  obtain ⟨hp, t⟩ := I0_le_iff.1 h0
  suffices ∀ s : Finset {a : Fin (n + 1) × Fin (n + 1) // a.1 ≠ a.2}, ∃ g ∈ U, F.ε g = 1 ∧ ∀ a ∈ s, z.pt.χ a.1.1 g ≠ z.pt.χ a.1.2 g from
    let ⟨g, m, e, H⟩ := this .univ; ⟨g, m, fun i l c => by_contra fun ne => H ⟨(i, l), ne⟩ (Finset.mem_univ _) c, e⟩
  intro s
  induction s using Finset.induction generalizing U g with
  | empty => exact ⟨g, m, e, by simp⟩
  | insert a s nm ih =>
    obtain ⟨⟨i, l⟩, ne : i ≠ l⟩ := a
    obtain ⟨g, m, e, c⟩ : ∃ g ∈ U, F.ε g = 1 ∧ z.pt.χ i g ≠ z.pt.χ l g := by
      by_contra! H
      have := LinearMap.ext_on (f := Matrix.entryLinearMap z.k z.k i i) (g := Matrix.entryLinearMap z.k z.k l l) h <| by
        rintro _ ⟨γ, hγ : _ = _, rfl⟩
        obtain ⟨r, a, c⟩ := (((mapClusterPt_one_atTop_pow γ).frequently ((o.preimage (continuous_const_mul g)).eventually_mem (by simpa))).and_eventually
          (Filter.eventually_ne_atTop 0)).exists
        let χ := χHom z.isPt.1 t
        have : χ i (g * γ ^ r) = χ l (g * γ ^ r) := H _ a (by simp [e, hγ])
        simp only [map_mul, map_pow, show χ i g = χ l g from H g m e] at this
        exact χ_eq_of_pow hp c (((Group.isUnit g).map (χ l)).mul_left_cancel this)
      simpa [ne] using LinearMap.congr_fun this (Matrix.single i i 1)
    obtain ⟨g, m, e, H⟩ := ih (o.sdiff ((z.isPt.cont_y i i).isClosed_eq (z.isPt.cont_y l l))) ⟨m, c⟩ e
    exact ⟨g, m.1, e, (Finset.forall_mem_insert ..).2 ⟨m.2, H⟩⟩
theorem spans_open (h0 : I0 n b S ≤ z.ker) (h : z.pt.Spans) (H : OpenSubgroup F.G) :
    Submodule.span z.k ((fun g => (z.pt.x g).y) '' {g | F.ε g = 1 ∧ g ∈ H}) = ⊤ := by
  refine top_unique (h.ge.trans (Submodule.span_le.2 ?_))
  rintro _ ⟨g, e, rfl⟩
  by_contra m
  have c : IsCont (Y n b S) fun g => (z.pt.x g).y := IsCont.pi fun i => .pi (z.isPt.cont_y i)
  obtain ⟨g, m, inj, e⟩ := Univ.regular_mem h0 h (c.isClosed_mem
    ((Submodule.span z.k ((fun g => (z.pt.x g).y) '' {g | F.ε g = 1 ∧ g ∈ H})).restrictScalars _)).isOpen_compl m e
  obtain ⟨r, a, ne⟩ := (((mapClusterPt_one_atTop_pow g).frequently (H.isOpen.eventually_mem H.one_mem)).and_eventually (Filter.eventually_ne_atTop 0)).exists
  have := Univ.mem_adjoin_pow (I0_le_iff.1 h0).2 (z.pt.x g).y (m := r) fun i l e => inj (Univ.χ_eq_of_pow (h0 p_mem_I0) ne e)
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at this
  refine m (Submodule.span_mono (M := Mat n z.k) (fun y hy => ?_) this)
  obtain ⟨j, rfl⟩ := (Submonoid.mem_closure_singleton (M := Ot z.pt.t)).1 hy
  let ρ : F.G →* Ot z.pt.t := ⟨⟨fun g => Ot.of _ (z.pt.x g).y, by simp [z.isPt.one]⟩, fun _ _ => by simp [z.isPt.mul]⟩
  exact ⟨(g ^ r) ^ j, ⟨by simp [e], H.1.pow_mem a j⟩, show ρ ((g ^ r) ^ j) = (ρ g ^ r) ^ j by simp only [map_pow]⟩
theorem dense_regular (h0 : I0 n b S ≤ z.ker) (h : z.pt.Spans) :
    IsTest S {g | Function.Injective fun i => z.pt.χ i g} ∧
      {g | F.ε g = 1} ⊆ closure {g | (Function.Injective fun i => z.pt.χ i g) ∧ F.ε g = 1} := by
  let χ := Univ.χHom z.isPt.1 (I0_le_iff.1 h0).2
  have e (i) : z.pt.χ i = χ i := rfl
  refine ⟨⟨?_, fun g m k => ?_, fun g m k u => ?_, (Univ.regular_mem h0 h isOpen_univ trivial (map_one _)).imp fun _ a => a.2⟩,
    fun g e => mem_closure_iff.2 fun U o m => Univ.regular_mem h0 h o m e⟩
  · simp only [Function.injective_iff_pairwise_ne, Pairwise, Set.setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun l => isOpen_iInter_of_finite fun _ =>
      ((z.isPt.cont_y i i).isClosed_eq (z.isPt.cont_y l l)).isOpen_compl
  · have this (i) : χ i (k * g * k⁻¹) = χ i g := by rw [map_mul, mul_comm, ← map_mul, inv_mul_cancel_left]
    simpa only [Set.mem_setOf_eq, e, this] using m
  · have this (i) : χ i k = 1 := by simp [← e, GPt.χ, z.isPt.unr k u]
    simpa [e, this] using m

theorem finite_fib (hp : (p : Y n b S) ∈ z.ker) (J) : FiniteDimensional z.k ((upt n b S).fib z.f J) := (Univ.open_fib _ J).1 z hp
theorem openOn_free (J) : OpenOn (.span {(p : Y n b S)}) (IsFree J) :=
  Univ.open_congr (Univ.open_and (openOn_spans.mono bot_le) (Univ.open_exists fun r => Univ.open_exists
    fun _ : J ⊆ S.primes ∧ r + F.d * ((n + 1) * (n + 2)) + (n + 1) * tamePrimeCount J ≤ expectedDimension n S => (Univ.open_fib (upt n b S) J).2 r))
    fun z l => ⟨fun h => ⟨h.spans, _, ⟨h.subset, h.le⟩, le_rfl⟩, fun ⟨s, r, ⟨a, c⟩, e⟩ => ⟨l (Ideal.mem_span_singleton_self _), a, s, by omega⟩⟩
theorem IsFree.at (h : IsFree J z) (l : S ≤ T) (hT : T.IsDeep) : IsFree J (z.at l) := by
  refine ⟨by simpa using h.p_mem, h.subset.trans (primes_subset.2 l), by rw [Point.pt_at]; exact h.spans, ?_⟩
  obtain ⟨s, e, c⟩ := exists_ker_lower (n := n) (b := b) l hT
  have := Univ.fib_comap (upt n b T) (lower_surjective l) e z.f J
  rw [universalPoint_map_lower] at this
  have : finrank (z.at l).k ((upt n b T).fib (z.at l).f J) ≤ _ := this (finite_fib h.p_mem J)
  have := h.le
  omega
theorem IsFree.anti (h : IsFree J z) (hS : S.IsDeep) {J'} (l : J' ⊆ J) : IsFree J' z := by
  refine ⟨h.p_mem, l.trans h.subset, h.spans, le_trans ?_ h.le⟩
  have := Univ.fib_anti h.p_mem (isLocPt_universalPoint n b S).1 l fun v m => hS _ (S.mem_primes.1 (h.subset m))
  rw [← Univ.tamePrimeCount_sdiff l]; linarith

end ArtinAllFields.Gal
