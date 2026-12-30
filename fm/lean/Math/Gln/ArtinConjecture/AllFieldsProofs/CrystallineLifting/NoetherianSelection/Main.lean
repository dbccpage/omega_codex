import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.NoetherianSelection.TopologicalGenerators
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.NoetherianSelection.Evaluation
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
noncomputable section
namespace ArtinAllFieldsProofs.NoetherianSelection
open ArtinAllFieldsProofs.CrystallinePath ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L Filter Topology
variable {p : ℕ} [Fact p.Prime]

theorem coe_ints_mem_OE {E : PField p} (o : IntegerSubring₂ E) : (o : PadicAlgCl p) ∈ LocalLiftingRing.OE E := LocalLiftingRing.mem_coefficientRing_iff.2 o.2

def wAt (ws : ℕ → ℕ) : Option ℕ → ℕ := fun n => n.elim 0 ws

def vAt {N : ℕ} (T : Set ℕ) [DecidablePred (· ∈ T)] (Vs : ℕ → PadicHodge.LRep p N) (Vinf : PadicHodge.LRep p N) :
    Option ℕ → PadicHodge.LRep p N :=
  fun n => n.elim Vinf fun m => if m ∈ T then Vs m else Vinf

theorem main : ST.subsequenceSelection (p := p) := by
  classical
  intro C ws Vs Vinf hVs hVinf hmem hmem' hunif hone hp2 hdeep T hT
  have hp : p.Prime := Fact.out
  set q := ‖(p : PadicAlgCl p)‖ with hqdef
  have hq : 0 < q := p_pos
  have hp0 : (p : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 (hunif q hq)
  let T' : Set ℕ := {n | n ∈ T ∧ n0 ≤ n}
  have hT' : T'.Infinite := (hT.sdiff (Set.finite_lt_nat n0)).mono fun n hn => ⟨hn.1, not_lt.1 hn.2⟩
  let W := vAt T' Vs Vinf
  let H0 : Subgroup (PadicAbsoluteGaloisGroup₂ p) := (UnramifiedQuadraticBase C).fixingSubgroup
  have hW : ∀ n, PadicHodge.IsRepL H0 (W n) := by
    rintro (_ | n)
    · exact hVinf
    · by_cases h : n ∈ T' <;> simp only [W, vAt, Option.elim_some, h, if_true, if_false]
      · exact hVs n
      · exact hVinf
  have hWmem : ∀ n, ∀ g ∈ H0, ∀ i j, (W n g).val i j ∈ UnramifiedQuadraticBase C ∧ ‖(W n g).val i j‖ ≤ 1 := by
    rintro (_ | n)
    · exact hmem'
    · by_cases h : n ∈ T' <;> simp only [W, vAt, Option.elim_some, h, if_true, if_false]
      · exact hmem n
      · exact hmem'
  have hWdiff : ∀ n, ∀ g ∈ H0, ∀ i j, ‖(W n g).val i j - (Vinf g).val i j‖ < q := by
    rintro (_ | n) g hg i j
    · simpa [W, vAt] using hq
    · by_cases h : n ∈ T' <;> simp only [W, vAt, Option.elim_some, h, if_true, if_false]
      · exact hn0 n h.2 g hg i j
      · simpa using hq
  let red : PadicAbsoluteGaloisGroup₂ p →* (ZMod p)ˣ := (Units.map (PadicInt.toZMod (p := p)).toMonoidHom).comp epsL
  let H1 : Subgroup (PadicAbsoluteGaloisGroup₂ p) := H0 ⊓ red.ker
  have hred : ∀ g : PadicAbsoluteGaloisGroup₂ p, g ∈ red.ker ↔ (p : ℤ_[p]) ∣ (epsL g : ℤ_[p]) - 1 := fun g => by
    rw [MonoidHom.mem_ker, ← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod,
      RingHom.mem_ker, map_sub, map_one, sub_eq_zero, Units.ext_iff]
    rfl
  have hH1 : IsOpen (H1 : Set (PadicAbsoluteGaloisGroup₂ p)) := by
    refine (hVinf.1).inter ?_
    have hs : ((red.ker : Subgroup (PadicAbsoluteGaloisGroup₂ p)) : Set (PadicAbsoluteGaloisGroup₂ p)) = (fun g => ((epsL g : ℤ_[p]) - 1)) ⁻¹' {x | ‖x‖ < 1} := by
      ext g
      simp only [SetLike.mem_coe, hred, Set.mem_preimage, Set.mem_ofPred_eq, PadicInt.norm_lt_one_iff_dvd]
    change IsOpen ((red.ker : Subgroup (PadicAbsoluteGaloisGroup₂ p)) : Set (PadicAbsoluteGaloisGroup₂ p))
    rw [hs]
    exact (isOpen_lt continuous_norm continuous_const).preimage
      ((Units.continuous_val.comp (cyclotomicCharacter.continuous p ℚ_[p] (PadicAlgCl p))).sub continuous_const)
  have hW1 : ∀ n, ∀ g ∈ H1, ∀ i j, ‖((W n g).val - 1) i j‖ ≤ q := by
    rintro (_ | n) g ⟨hg, hr⟩ i j
    · exact (hone 0 g hg ((hred g).1 hr) i j).2
    · by_cases h : n ∈ T' <;> simp only [W, vAt, Option.elim_some, h, if_true, if_false]
      · exact (hone n g hg ((hred g).1 hr) i j).1
      · exact (hone n g hg ((hred g).1 hr) i j).2
  obtain ⟨R, hR, happ⟩ := gen_fin (N := C.N) H1 hH1
  let ι := Option (R × Fin C.N × Fin C.N)
  let c : Option ℕ → ι → PadicAlgCl p := fun n i => i.elim ((wAt ws n : PadicAlgCl p) / p)
    fun x => ((W n x.1.1).val x.2.1 x.2.2 - (Vinf x.1.1).val x.2.1 x.2.2) / p
  have hdiv : ∀ m : ℕ, ∀ a : ℕ, p ^ m ∣ a → ‖(a : PadicAlgCl p)‖ ≤ q ^ m := by
    rintro m _ ⟨a, rfl⟩
    rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (pow_nonneg hq.le m) (IsUltrametricDist.norm_natCast_le_one _ _)
  have hcK : ∀ n i, c n i ∈ UnramifiedQuadraticBase C := by
    rintro n (_ | ⟨⟨r, hr⟩, i, j⟩)
    · exact div_mem (natCast_mem _ _) (natCast_mem _ _)
    · exact div_mem (sub_mem (hWmem n r (hR r hr).1 i j).1 (hmem' r (hR r hr).1 i j).1) (natCast_mem _ _)
  have hc1 : ∀ n i, ‖c n i‖ < 1 := by
    rintro n (_ | ⟨⟨r, hr⟩, i, j⟩) <;> simp only [c, Option.elim_none, Option.elim_some, norm_div]
    · rw [div_lt_one hq]
      refine (hdiv 2 _ ?_).trans_lt ?_
      · cases n with
        | none => exact dvd_zero _
        | some n => exact hp2 n
      · rw [pow_two]
        exact mul_lt_of_lt_one_left hq p_lt
    · rw [div_lt_one hq]
      exact hWdiff n r (hR r hr).1 i j
  have hlim : ∀ i, Tendsto (fun n : ℕ => c (some n) i) atTop (𝓝 (c none i)) := by
    rintro (_ | ⟨⟨r, hr⟩, i, j⟩) <;> simp only [c, Option.elim_none, Option.elim_some] <;>
      refine Tendsto.div_const ?_ _ <;> refine Metric.tendsto_atTop.2 fun ε hε => ?_
    · obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (p_lt (p := p))
      obtain ⟨M, hM⟩ := eventually_atTop.1 (hdeep m)
      refine ⟨M, fun n hn => ?_⟩
      simpa [wAt, dist_eq_norm] using (hdiv m _ (hM n hn)).trans_lt hm
    · obtain ⟨M, hM⟩ := eventually_atTop.1 (hunif ε hε)
      refine ⟨M, fun n hn => ?_⟩
      by_cases h : n ∈ T'
      · simpa [W, vAt, h, dist_eq_norm] using hM n hn r (hR r hr).1 i j
      · simpa [W, vAt, h, dist_eq_norm] using hε
  have fdC : FiniteDimensional ℚ_[p] (UnramifiedQuadraticBase C) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  obtain ⟨S, hST, hS, hsel⟩ := sel (c := c) (UnramifiedQuadraticBase C) fdC hcK hc1 hlim T' hT'
  refine ⟨S, fun n hn => (hST hn).1, hS, ?_⟩
  intro 𝒦 fdK hBig I _ E ϖ hCoef Z w ρ z hSF hinf
  obtain ⟨fd, hKE, -, hϖ1, -, hϖ3⟩ := hCoef
  let A := ClosedCoordinateFunctionRing E c
  have hcE : ∀ n i, c n i ∈ E := fun n i => hKE (hcK n i)
  have hcle : ∀ n i, ‖c n i‖ ≤ 1 := fun n i => (hc1 n i).le
  have hnat : ∀ a : ℕ, (fun _ => (a : PadicAlgCl p)) ∈ A := fun a => natCast_mem A a
  have hone' : ∀ g ∈ H1, ∀ i j, (fun n => ((W n g).val - 1) i j / p) ∈ A := by
    let G : Set (PadicAbsoluteGaloisGroup₂ p) := {g | g ∈ H1 ∧ ∀ i j, (fun n => ((W n g).val - 1) i j / p) ∈ A}
    have hG : ∀ h ∈ Submonoid.closure (R : Set (PadicAbsoluteGaloisGroup₂ p)), h ∈ G := by
      intro h hh
      induction hh using Submonoid.closure_induction with
      | mem r hr =>
        refine ⟨hR r hr, fun i j => ?_⟩
        have e : (fun n => ((W n r).val - 1) i j / p) =
            (fun n => c n (some (⟨r, hr⟩, i, j))) + fun _ => ((Vinf r).val - 1) i j / p := by
          funext n
          simp only [c, Option.elim_some, Pi.add_apply, Matrix.sub_apply]
          ring
        rw [e]
        refine add_mem (coord_mem _) (const_mem (LocalLiftingRing.mem_coefficientRing_iff.2 ⟨div_mem (sub_mem (hKE (hmem' r (hR r hr).1 i j).1) ?_) (natCast_mem _ _), ?_⟩))
        · rw [Matrix.one_apply]; split
          · exact one_mem _
          · exact zero_mem _
        · rw [norm_div, div_le_one hq]
          exact hW1 none r (hR r hr) i j
      | one =>
        refine ⟨one_mem _, fun i j => ?_⟩
        have e : ∀ n, W n 1 = 1 := fun n => by
          have h := (hW n).2.1 1 H0.one_mem 1 H0.one_mem
          rw [mul_one] at h
          exact left_eq_mul.1 h
        simp only [e, Units.val_one, sub_self, Matrix.zero_apply, zero_div]
        exact zero_mem A
      | mul a b _ _ ha hb =>
        refine ⟨mul_mem ha.1 hb.1, fun i j => ?_⟩
        have e : (fun n => ((W n (a * b)).val - 1) i j / p) = (fun n => ((W n a).val - 1) i j / p) +
            (fun n => ((W n b).val - 1) i j / p) + (fun _ => (p : PadicAlgCl p)) *
              ∑ k, (fun n => ((W n a).val - 1) i k / p) * fun n => ((W n b).val - 1) k j / p := by
          funext n
          rw [(hW n).2.1 a ha.1.1 b hb.1.1, Units.val_mul,
            show (W n a).val * (W n b).val - 1 = ((W n a).val - 1) + ((W n b).val - 1) +
              ((W n a).val - 1) * ((W n b).val - 1) by noncomm_ring]
          simp only [Pi.add_apply, Pi.mul_apply, Finset.sum_apply, Matrix.add_apply, Matrix.mul_apply, add_div,
            Finset.mul_sum, Finset.sum_div]
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          field_simp
        rw [e]
        exact add_mem (add_mem (ha.2 i j) (hb.2 i j)) (mul_mem (hnat p) (sum_mem fun k _ => mul_mem (ha.2 i k) (hb.2 k j)))
    intro g hg i j
    refine (isClosed_Aset (E := E) (c := c)).closure_subset (mem_closure_iff_nhds.2 fun U hU => ?_)
    obtain ⟨F, t, ht, htU⟩ := Filter.mem_pi'.1 (nhds_pi (a := fun n => ((W n g).val - 1) i j / p) ▸ hU)
    have hb : ∀ n, ∃ δ > 0, Metric.closedBall (((W n g).val - 1) i j / p) δ ⊆ t n := fun n =>
      Metric.nhds_basis_closedBall.mem_iff.1 (ht n)
    choose δ hδ hδt using hb
    obtain ⟨ε, hε, hεδ⟩ : ∃ ε > 0, ∀ n ∈ F, ε / q ≤ δ n := by
      have h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ n ∈ (F : Set (Option ℕ)), ε / q ≤ δ n :=
        F.finite_toSet.eventually_all.2 fun n _ => Eventually.filter_mono nhdsWithin_le_nhds
          (((continuous_id.div_const q).tendsto' 0 0 (by simp)).eventually (eventually_le_nhds (hδ n)))
      obtain ⟨ε, h1, h2⟩ := (h.and self_mem_nhdsWithin).exists
      exact ⟨ε, h2, h1⟩
    obtain ⟨h, hh, hhg⟩ := happ W (fun n a ha b hb => (hW n).2.1 a ha.1 b hb.1)
      (fun n => (hW n).2.2.mono fun a ha => ha.1) hW1 F ε hε g hg
    refine ⟨_, htU fun n hn => hδt n ?_, (hG h hh).2 i j⟩
    rw [Metric.mem_closedBall, dist_eq_norm, ← sub_div, norm_div, Matrix.sub_apply, Matrix.sub_apply,
      sub_sub_sub_cancel_right]
    exact (div_le_div_of_nonneg_right (hhg n hn i j) hq.le).trans (hεδ n hn)
  have hwA : (fun n => (wAt ws n : PadicAlgCl p) / p) ∈ A := coord_mem (E := E) (c := c) none
  have hzs : ∀ i, ∃ a : ℕ, basePointMarks C 𝒦 i = 1 + (p : PadicAlgCl p) * a := by
    intro i
    have : ∀ m : ℕ, ∃ a : ℕ, (1 + p) ^ m = 1 + p * a := by
      intro m
      induction m with
      | zero => exact ⟨0, by simp⟩
      | succ m ih =>
        obtain ⟨a, ha⟩ := ih
        exact ⟨a + 1 + p * a, by rw [pow_succ, ha]; ring⟩
    obtain ⟨a, ha⟩ := this (2 ^ (i.val + 1) * (resDeg 𝒦 / 2))
    exact ⟨a, by rw [basePointMarks, zs, ← pow_mul]; exact_mod_cast ha⟩
  choose za hza using hzs
  have hHK : ∀ s ∈ 𝒦.fixingSubgroup, s ∈ H1 := fun s hs =>
    ⟨IntermediateField.fixingSubgroup_antitone hBig.1 hs, (hred s).2 (hBig.2 s hs)⟩
  obtain ⟨q0, hq0⟩ := (dvd_pow_self ϖ (three_ne_zero)).trans hϖ3
  have hq0' : (p : PadicAlgCl p) = ϖ * q0 := by simpa using congrArg Subtype.val hq0
  have hϖ0 : (ϖ : PadicAlgCl p) ≠ 0 := fun h => hp0 (by rw [hq0', h, zero_mul])
  let S' : Set ℕ := {n | n ∈ S ∧ ThroughV C w ρ z (ws n) (Vs n) (basePointMarks C 𝒦)}
  choose b hbw hbρ hbz using fun n : S' => n.2.2
  have hWS : ∀ n ∈ S, W (some n) = Vs n := fun n hn => by simp [W, vAt, hST hn]
  let Q : Subalgebra (IntegerSubring₂ E) Z :=
    { carrier := {a | ∃ f ∈ A, ∀ n : S', f (some n.1) = (b n).f a}
      one_mem' := ⟨1, one_mem _, fun n => by simp⟩
      zero_mem' := ⟨0, zero_mem _, fun n => by simp⟩
      mul_mem' := fun ⟨f, hf, h⟩ ⟨g, hg, h'⟩ => ⟨f * g, mul_mem hf hg, fun n => by simp [h n, h' n]⟩
      add_mem' := fun ⟨f, hf, h⟩ ⟨g, hg, h'⟩ => ⟨f + g, add_mem hf hg, fun n => by simp [h n, h' n]⟩
      algebraMap_mem' := fun o => ⟨fun _ => (o : PadicAlgCl p), const_mem (coe_ints_mem_OE o), fun n => ((b n).lin o).symm⟩ }
  have hgen : ∀ x : Z, x ∈ {c : Z | algebraMap (IntegerSubring₂ E) Z ϖ * c = w ∨
      (∃ u i, algebraMap (IntegerSubring₂ E) Z ϖ * c = z u i - 1) ∨
      (∃ u s i j, algebraMap (IntegerSubring₂ E) Z ϖ * c = (ρ u s - 1) i j)} → x ∈ Q := by
    intro x hx
    have key : ∀ f : Option ℕ → PadicAlgCl p, f ∈ A →
        (∀ n : S', (ϖ : PadicAlgCl p) * (b n).f x = p * f (some n.1)) → x ∈ Q := fun f hf h =>
      ⟨(fun _ => (q0 : PadicAlgCl p)) * f, mul_mem (const_mem (coe_ints_mem_OE q0)) hf, fun n =>
        mul_left_cancel₀ hϖ0 (by rw [h n, hq0', Pi.mul_apply, mul_assoc])⟩
    have hb' : ∀ n, (ϖ : PadicAlgCl p) * (b n).f x = (b n).f (algebraMap (IntegerSubring₂ E) Z ϖ * x) := fun n => by
      rw [map_mul, (b n).lin]
    rcases hx with h | ⟨u, i, h⟩ | ⟨u, s, i, j, h⟩
    · refine key _ hwA fun n => ?_
      rw [hb', h, hbw, mul_div_cancel₀ _ hp0]
      rfl
    · refine key _ (hnat (za i)) fun n => ?_
      rw [hb', h, map_sub, map_one, hbz]
      simp only [hza, add_sub_cancel_left]
    · refine key _ (hone' s.1 (hHK s.1 s.2) i j) fun n => ?_
      rw [hb', h, mul_div_cancel₀ _ hp0, hWS n.1 n.2.1, Matrix.sub_apply, Matrix.sub_apply, map_sub,
        Matrix.one_apply, Matrix.one_apply]
      have := congrFun (congrFun (congrFun (congrFun (hbρ n) u) s) i) j
      simp only [pt, Matrix.map_apply] at this
      rw [this]
      split <;> simp
  have hall : ∀ a : Z, ∃ f ∈ A, ∀ n : S', f (some n.1) = (b n).f a := by
    intro a
    choose qk hqk hqm using fun k => hSF.gen a k
    choose f hf hfb using fun k => (Algebra.adjoin_le hgen (hqk k) : qk k ∈ Q)
    have hcl : IsClosed ((fun g : Option ℕ → PadicAlgCl p => fun n : S' => g (some n.1)) '' (A : Set _)) :=
      ((isCompact_Aset fd hcE hcle).image (continuous_pi fun n => continuous_apply _)).isClosed
    refine hcl.mem_of_tendsto (f := fun k => fun n : S' => (b n).f (qk k)) (b := atTop) ?_
      (Eventually.of_forall fun k => ⟨f k, hf k, funext (hfb k)⟩) |>.imp fun g hg => ⟨hg.1, congrFun hg.2⟩
    refine tendsto_pi_nhds.2 fun n => ?_
    obtain ⟨θ, hθ0, hθ1, hθ⟩ : ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ x ∈ IsLocalRing.maximalIdeal Z, ‖(b n).f x‖ ≤ θ := by
      have := Z.cnl.isNoetherianRing
      obtain ⟨G, hG⟩ := (IsNoetherian.noetherian (IsLocalRing.maximalIdeal Z) : (IsLocalRing.maximalIdeal Z).FG)
      refine ⟨((G.sup fun x => ‖(b n).f x‖₊ : NNReal) : ℝ), NNReal.coe_nonneg _, ?_, fun x hx => ?_⟩
      · rw [← NNReal.coe_one, NNReal.coe_lt_coe, Finset.sup_lt_iff zero_lt_one]
        exact fun x hx => (b n).lt x (hG ▸ Ideal.subset_span hx : x ∈ IsLocalRing.maximalIdeal Z)
      · rw [← hG] at hx
        induction hx using Submodule.span_induction with
        | mem x hx => exact NNReal.coe_le_coe.2 (Finset.le_sup (f := fun x => ‖(b n).f x‖₊) hx)
        | zero => simp
        | add x y _ _ hx hy => rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)
        | smul r x _ hx => rw [smul_eq_mul, map_mul, norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) ((b n).le r)).trans hx
    have hpow : ∀ k : ℕ, ∀ x ∈ IsLocalRing.maximalIdeal Z ^ k, ‖(b n).f x‖ ≤ θ ^ k := by
      intro k
      induction k with
      | zero => exact fun x _ => by simpa using (b n).le x
      | succ k ih =>
        intro x hx
        rw [pow_succ] at hx
        refine Submodule.mul_induction_on hx (fun u hu v hv => ?_) fun u v hu hv => ?_
        · rw [map_mul, norm_mul, pow_succ]
          exact mul_le_mul (ih u hu) (hθ v hv) (norm_nonneg _) (pow_nonneg hθ0 k)
        · rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hu hv)
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1))
    rw [norm_sub_rev, ← map_sub]
    exact hpow k _ (hqm k)
  choose F hFA hF using hall
  let X : Set (Option ℕ) := insert none (some '' S)
  have huniq : ∀ f g : Option ℕ → PadicAlgCl p, f ∈ A → g ∈ A → (∀ n : S', f (some n.1) = g (some n.1)) →
      ∀ m ∈ X, f m = g m := by
    intro f g hf hg h m hm
    have h0 := hsel E fd hKE (f - g) (sub_mem hf hg)
      (hinf.mono fun n hn => ⟨hn.1, sub_eq_zero.2 (h ⟨n, hn⟩)⟩)
    rcases hm with rfl | ⟨n, hn, rfl⟩
    · exact sub_eq_zero.1 h0.2
    · exact sub_eq_zero.1 (h0.1 n hn)
  obtain ⟨n1, hn1⟩ : S'.Nonempty := hinf.nonempty
  have hthru : ∀ m ∈ X, ThroughV C w ρ z (wAt ws m) (W m) (basePointMarks C 𝒦) := by
    intro m hm
    let fm : Z →+* PadicAlgCl p :=
      { toFun := fun a => F a m
        map_one' := huniq _ 1 (hFA 1) (one_mem _) (fun n => by simp [hF]) m hm
        map_zero' := huniq _ 0 (hFA 0) (zero_mem _) (fun n => by simp [hF]) m hm
        map_add' := fun x y => huniq _ (F x + F y) (hFA _) (add_mem (hFA x) (hFA y)) (fun n => by simp [hF]) m hm
        map_mul' := fun x y => huniq _ (F x * F y) (hFA _) (mul_mem (hFA x) (hFA y)) (fun n => by simp [hF]) m hm }
    refine ⟨⟨fm, fun o => ?_, fun a => ?_, fun a ha => ?_⟩, ?_, ?_, ?_⟩
    · exact huniq _ _ (hFA _) (const_mem (coe_ints_mem_OE o)) (fun n => by rw [hF]; exact (b n).lin o) m hm
    · exact (norm_sub_le_of_mem_Aset hcle zero_le_one (n := m) (m := m) (fun i => by simp) (hFA a)).1
    ·
      let δ : ℝ := ((Finset.univ : Finset ι).sup fun i => ‖c m i - c (some n1) i‖₊ : NNReal)
      have hδ1 : δ < 1 := by
        rw [← NNReal.coe_one, NNReal.coe_lt_coe, Finset.sup_lt_iff zero_lt_one]
        intro i _
        change ‖c m i - c (some n1) i‖ < 1
        rw [sub_eq_add_neg]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hc1 _ _) (by rw [norm_neg]; exact hc1 _ _))
      have h := (norm_sub_le_of_mem_Aset hcle (NNReal.coe_nonneg _ : (0:ℝ) ≤ δ) (n := m) (m := some n1)
        (fun i => NNReal.coe_le_coe.2 (Finset.le_sup (f := fun i => ‖c m i - c (some n1) i‖₊) (Finset.mem_univ i))) (hFA a)).2.2
      have h' : ‖F a (some n1)‖ < 1 := by rw [hF a ⟨n1, hn1⟩]; exact (b ⟨n1, hn1⟩).lt a ha
      change ‖F a m‖ < 1
      rw [← sub_add_cancel (F a m) (F a (some n1))]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (h.trans_lt hδ1) h')
    · refine huniq _ (fun n => (wAt ws n : PadicAlgCl p)) (hFA w) ?_ (fun n => by rw [hF, hbw]; rfl) m hm
      have : (fun n => (wAt ws n : PadicAlgCl p)) = (fun _ => (p : PadicAlgCl p)) * fun n => (wAt ws n : PadicAlgCl p) / p :=
        funext fun n => by rw [Pi.mul_apply, mul_div_cancel₀ _ hp0]
      rw [this]
      exact mul_mem (hnat p) hwA
    · funext u s
      ext i j
      refine huniq _ (fun n => (W n s.1).val i j) (hFA _) ?_ (fun n => ?_) m hm
      · have : (fun n => (W n s.1).val i j) = (fun _ => (p : PadicAlgCl p)) * (fun n => ((W n s.1).val - 1) i j / p) +
            fun _ => (1 : Matrix (Fin C.N) (Fin C.N) (PadicAlgCl p)) i j :=
          funext fun n => by simp [mul_div_cancel₀ _ hp0]
        rw [this]
        refine add_mem (mul_mem (hnat p) (hone' s.1 (hHK s.1 s.2) i j)) ?_
        rw [Matrix.one_apply]; split
        · exact one_mem A
        · exact zero_mem A
      · rw [hF, hWS n.1 n.2.1]
        exact congrFun (congrFun (congrFun (congrFun (hbρ n) u) s) i) j
    · intro u i
      refine huniq _ (fun _ => basePointMarks C 𝒦 i) (hFA _) ?_ (fun n => by rw [hF, hbz]) m hm
      rw [hza]
      exact add_mem (one_mem A) (mul_mem (hnat p) (hnat (za i)))
  refine ⟨fun n hn => ?_, ?_⟩
  · have := hthru (some n) (Or.inr ⟨n, hn, rfl⟩)
    rwa [hWS n hn] at this
  · simpa [wAt, W, vAt] using hthru none (Or.inl rfl)

end ArtinAllFieldsProofs.NoetherianSelection
