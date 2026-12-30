import Gln.GaussianModel.AllRanks.ShtukaField.Cone.LucasCongruence

noncomputable section

namespace Grand.Conjugates
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms.Planes Filter Topology 𝔸 Far Finset NumberField
open GaussianFoundations.Integers (constants)
open GaussianFoundations.Motives (Qbar GalQ)
open GaussianFoundations.Motives.Fields (layer IsFrob)

variable {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) {n k : ℕ} {ι : Type} [Finite ι] {Z : L.Sub ι} (g : GL (Fin n) 𝔸) (α : Fin n → layer k) (f : Gal(layer k/ℚ))

theorem eventually_count_le (t : FarTest L n) : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ 𝔭, IsFrob p 𝔭 f → (point g α).count W t ≤ (point g (f • α)).count W t := by
  refine Motives.eventually_primes_iff.1 ?_
  obtain l | l := le_or_gt ((point g α).count W t) ((point g (f • α)).count W t)
  · exact .of_forall fun _ _ _ => l
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt (sub_pos.2 l) (2 * Fintype.card t.Slots)
  obtain ⟨h, c⟩ := (eventually_congruent W g α f t.toLayout d).exists
  refine c.mono fun p c 𝔭 frob => ?_
  have := (c frob 0).value_le
  rw [FarPoint.sameCounts_scale, FarPoint.sameCounts_scale] at this
  unfold FarPoint.count at small ⊢; linarith

theorem sameCounts : SameCounts (constants L).incl ((point g α).model W) (constants L).incl ((point g (f • α)).model W) := fun t => by
  let φ (f : Gal(layer k/ℚ)) := (point g (f • α)).count W t
  let H : Subgroup Gal(layer k/ℚ) := ⟨⟨⟨{f | ∀ a, φ (f * a) = φ a}, fun x y a => by rw [mul_assoc, x, y]⟩, by simp⟩, fun x a => by rw [← x, mul_inv_cancel_left]⟩
  obtain ⟨σ, rfl⟩ := GalQ.res_surjective _ f
  suffices H.comap (GalQ.res _) = ⊤ by simpa [φ, FarPoint.count] using this.ge (Subgroup.mem_top σ) 1
  refine Motives.Fields.eq_top_of_frobenius (mem_of_superset ((layer k).fixingSubgroup_isOpen.mem_nhds (one_mem _))
    fun σ m => Subgroup.mem_comap.2 ((GalQ.res_eq_one _).2 m ▸ one_mem H)) ?_
  filter_upwards [eventually_all.2 fun f => eventually_all.2 fun a : Gal(layer k/ℚ) => eventually_count_le W g (a • α) f t] with p h prime
  obtain ⟨σ, s⟩ := Motives.exists_isFrobenius prime
  obtain ⟨𝔭, i, m, frob⟩ := s.res (E := layer k)
  refine ⟨σ, fun a => ((sum_eq_sum_iff_of_le fun a _ => ?_).1 (Equiv.sum_comp (.mulLeft (GalQ.res _ σ)) φ).symm a (mem_univ a)).symm, s⟩
  simpa only [φ, Equiv.coe_mulLeft, mul_smul] using h _ a prime ⟨𝔭, i, fun z => prime.ne_zero (by simpa using z.le m)⟩ ⟨m, frob⟩

variable (L k) [Arith L]

abbrev field : SubField L := coverField L (algebraMap (layer k) Qbar)

variable {k}

def conj : PartialFieldEmb (field L k) L := (sameCounts (matrices L) 1 (Module.finBasis ℚ (layer k)) f).emb

variable {L} (z : field L k Z)
include z

theorem conj_mem : field L k (conj L f Z) := FarPoint.invariants_le_coverField _ (fun _ => ⟨_, rfl⟩) ((sameCounts (matrices L) 1 (Module.finBasis ℚ (layer k)) f).emb_mem z)

theorem gap_conj (e : FarFormula L n ι) :
    e.gap (constants L).incl ((point g (f • α)).model (matrices L)) (conj L f Z) = e.gap (constants L).incl ((point g α).model (matrices L)) Z := by
  let b := Module.finBasis ℚ (layer k)
  obtain ⟨u, v, h⟩ := FarPoint.exists_relabel_map (matrices L) g 1 fun t => b.repr (∑ a, t a • α a)
  have x := h _ _ (fun t => by rw [site_conj 1 b f, site_conj g α f, b.sum_repr]) 0
  have y := h _ _ (fun t => by rw [site_point 1 b, site_point g α, b.sum_repr]) 0
  simp only [FarModel.scale_zero] at x y
  rw [x, y]; exact (sameCounts (matrices L) 1 b f).gap_emb z (e.relabel u v)

theorem conj_mul (h) : conj L (f * h) Z = conj L f (conj L h Z) :=
  SameCounts.emb_eq_of_le _ z fun e => by rw [mul_smul, gap_conj _ _ _ (conj_mem h z), gap_conj _ _ _ z]

omit z in
variable {g α f} in
theorem conj_eq (z : invariants (constants L).incl ((point g α).model (matrices L)) Z) (fix : f • α = α) : conj L f Z = Z :=
  eq_of_gap (gap_conj g α f (FarPoint.invariants_le_coverField _ (fun _ => ⟨_, rfl⟩) z)) fun ε p => (z ε p).imp fun _ a => ⟨a, by rwa [fix]⟩

theorem intField_of_fixed (fix : ∀ f : Gal(layer k/ℚ), conj L f Z = Z) : intField L Z := by
  let b := Module.finBasis ℚ (layer k)
  have c := FarPoint.precode_emb ((point 1 b).precode_model (matrices L)) z
  have u := FarPoint.uniformContinuous_emb (x := point 1 b) z
  obtain ⟨m, flow⟩ := FarPoint.intClosure_and_frob (x := point 1 b) z
  simp only [← flow] at c u
  refine (closedFlow L).zero m ▸ Precode.mem_intField ⟨c.cheap, fun ε pos => ?_⟩ u 0
  obtain ⟨e, near⟩ : ∃ e : FarFormula L _ ι, e.gap (constants L).incl ((point 1 b).model (matrices L)) Z < ε / 2 := z _ (half_pos pos)
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt (sub_pos.2 near) (4 * Fintype.card e.Slots)
  obtain ⟨h, (h0 : 0 < h), all⟩ := (eventually_mem_nhdsWithin.and (eventually_all.2 fun f => eventually_congruent (matrices L) 1 b f e.toLayout d)).exists
  refine ⟨h, h0, fun ξ => ((eventually_all.2 all).filter_mono mostPrimes_le).mono fun p all _ => ?_⟩
  obtain ⟨s, above⟩ := (Ideal.finite_factors (I := .span {((p : ℕ) : 𝓞 (layer k))}) (by simpa using p.2.ne_zero)).exists_finset
  simp only [Set.mem_ofPred, Ideal.dvd_span_singleton] at above
  have r : 0 ≤ h * Real.exp (ξ - Real.log (p : ℕ)) * Real.log (p : ℕ) := by positivity
  refine le_of_mul_le_mul_left ?_ (posDiv_cross (W := matrices L) h0 ξ p).pos
  rw [crossDiv, show h * Real.exp ξ * (Real.log (p : ℕ) / (p : ℕ)) = h * Real.exp (ξ - Real.log (p : ℕ)) * Real.log (p : ℕ) by
    rw [Real.exp_sub, Real.exp_log (Integers.prime_pos p)]; ring, ← (matrices L).splitting.sum_part s above, smul_sum,
    mul_distAt_sum _ _ (fun _ _ => smul_nonneg r ((matrices L).splitting.part_nonneg _ _)) fun _ _ _ _ ne => ?_, map_sum, sum_mul]
  · refine sum_le_sum fun 𝔭 mem => ?_
    obtain ⟨f, frob⟩ := exists_isFrob p.2 ((above _).1 mem)
    have c := all f frob (ξ - Real.log (p : ℕ))
    rw [sub_add_cancel] at c
    refine mul_le_mul_of_nonneg_left ?_ c.pos.pos.le
    grw [distAt_comm c.pos, c.distAt_le ((((sameCounts _ 1 b f).trans (FarPoint.sameCounts_scale _ _ _)).symm).trans (FarPoint.sameCounts_scale _ _ _)),
      FarPoint.gap_frob_of_invariant z, FarPoint.gap_frob_of_invariant z]
    linarith [fix f ▸ gap_conj 1 b f z e, mul_nonneg (Fintype.card e.Slots).cast_nonneg d.le]
  · beta_reduce; rw [Probe.smul_inf r, (matrices L).splitting.part_inf ne, smul_zero]

end Grand.Conjugates
