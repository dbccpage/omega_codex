import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Ascent.ArtinRelation
open Matrix Function
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinSoluble.L.Crys.CrystallineAscent
open Lines
variable {p : ℕ} [Fact p.Prime] {C A ν : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [Fintype ν] [DecidableEq ν] {S : Site p C A ν}
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  {S' : Site p C A ν} {X : Geo S} {X' : Geo S'} (E : X.Step X') {χ : S.X} {n : Type} [Fintype n] [DecidableEq n]
  {Q : n → Marked p} {γ : X.K.toSubgroup} {y : S.Pos A} {Z : n → C × C}

local notation "𝐫" => IsJet.r (C := C) (A := A)

theorem exists_other (gen : χ ∈ S.gen) (j : ν) {x : S.Pos A} (hx : ∀ k, x k ∈ S.Z k.1 χ) (ind : LinearIndependent C (S.vec₀ x)) :
    ∃ y : S.Pos A, (∀ k, y k ∈ S.Z k.1 χ) ∧ LinearIndependent C (S.vec₀ y) ∧ (∀ k : S.Slot, k.1.1 ≠ S.v → y k = x k) ∧
      ¬ Submodule.span C (.range (S.vec₀ x)) ≤ .span C (.range (S.vec₀ y)) := by
  obtain ⟨o, ho⟩ : ∃ o : S.Slot, o.1.1 = S.v := ⟨⟨(S.v, j), 1, S.two_le _⟩, rfl⟩
  obtain ⟨P⟩ : Nonempty (BallNeighbourhood χ) := inferInstance
  have b := Site.basis gen o.1
  let f (k : Fin (S.a o.1.1)) := S.vec₀ x ⟨o.1, k⟩ o.1
  obtain ⟨l, out⟩ : ∃ l, red C (b.κ l χ) ∉ Submodule.span C (.range f) := by
    by_contra! h
    have ind : LinearIndependent C fun l => red C (b.κ l χ) := Fintype.linearIndependent_iff.2 fun c e l => by
      simpa [P.self (b.dual P)] using congrFun e (b.g l)
    have := FiniteDimensional.span_of_finite C (Set.finite_range f)
    have := (Submodule.finrank_mono (Submodule.span_le.2 (Set.range_subset_iff.2 h))).trans (finrank_range_le_card f)
    rw [finrank_span_eq_card ind, Fintype.card_fin, Fintype.card_fin] at this
    have := o.2.2; omega
  have le : Submodule.span C (.range (S.vec₀ x)) ≤ (Submodule.span C (.range f)).comap (.proj o.1) :=
    Submodule.span_le.2 (Set.range_subset_iff.2 fun ⟨c, k⟩ => by
      rcases eq_or_ne o.1 c with rfl | ne
      exacts [Submodule.subset_span (s := .range f) ⟨k, rfl⟩, by simp [Site.vec₀, Site.vec, ne]])
  let y := update x o (b.κ l χ)
  have out : S.vec₀ y o ∉ Submodule.span C (.range (S.vec₀ x)) := fun h => out (by simpa [y, Site.vec₀, Site.vec] using le h)
  have iy : LinearIndependent C (S.vec₀ y) := by
    have := (ind.option out).comp _ ((Equiv.swap (some o) none).injective.comp (Option.some_injective _))
    refine (congrArg (fun v : S.Slot → S.V C => LinearIndependent C v) (funext fun k => ?_)).mp this
    rcases eq_or_ne k o with rfl | ne
    · simp
    · simp [Equiv.swap_apply_of_ne_of_ne, ne, y, Site.vec₀, Site.vec]
  have := FiniteDimensional.span_of_finite C (Set.finite_range (S.vec₀ y))
  exact ⟨y, (forall_update_iff x fun k z => z ∈ S.Z k.1 χ).2 ⟨P.self (b.sec P l).mem, fun k _ => hx k⟩, iy,
    fun k ne => update_of_ne (by rintro rfl; exact ne ho) _ _, fun le => out ((Submodule.eq_of_le_of_finrank_eq le
      (by rw [finrank_span_eq_card ind, finrank_span_eq_card iy])).ge (Submodule.subset_span ⟨o, rfl⟩))⟩

variable (χ Q y Z) in
def SlopeSelmerVanishes (i : Fin p) : Prop := ∀ h ∈ sel X (reducedRepTwist X χ (E.ω ^ i.1)) (E.T₁ ∪ primes X.K Q) (S.vec₀ y),
  (∀ a, slope X Q X.ι₀ (Z a) a h = 0) → h ∈ Cob (reducedRepTwist X χ (E.ω ^ i.1))

theorem raise {W : MatRep _ ν C} {y h} (m : h ∈ sel X W (X.T ∪ primes X.K Q) y) : h ∈ sel X W (E.T₁ ∪ primes X.K Q) y :=
  ⟨⟨m.1.1, fun g i => m.1.2 g (inertiaOff_anti (Set.union_subset_union_left _ (E.sub.trans E.sub₁)) i)⟩, m.2⟩

variable {E}

theorem IsGreenFunctionAt.dead {o i Γ} (g : IsGreenFunctionAt E χ Q o i y Γ) (e : ∀ a ≠ o, Z a = (1, 0)) (ne : (Z o).1 + (Z o).2 * Γ ≠ 0) : SlopeSelmerVanishes E χ Q y Z i := fun h m s => by
  obtain ⟨a, b⟩ := g h m fun a n => by simpa [slope_apply, e a n] using s a
  have := s o
  rw [slope_apply, a] at this
  exact b (mul_left_cancel₀ ne (by linear_combination this))

theorem SlopeSelmerVanishes.low (d : SlopeSelmerVanishes E χ Q y Z 0) (h) (m : h ∈ sel X (twr X X.ι₀ χ) (X.T ∪ primes X.K Q) (S.vec₀ y)) :
    (∀ a, slope X Q X.ι₀ (Z a) a h = 0) → h ∈ Cob (twr X X.ι₀ χ) := by
  rw [SlopeSelmerVanishes, reducedRepTwist_pow_zero] at d; exact d h (raise E m)

section
variable {x : Fin p → S.Pos A} {x' : S'.Pos A} (F : E.Fine χ) (ls : IsSplitLineFamily E γ Q) (sp : E.IsSplit χ x x')
include F ls sp

theorem descend (d : ∀ i ≠ 0, SlopeSelmerVanishes E χ Q (x i) Z i) {k} (m : k ∈ sel X' (twr X' X'.ι₀ (χ.comp E.φ)) (X'.T ∪ primes X'.K (E.above Q)) (S'.vec₀ x'))
    (s : ∀ i, slope X' (E.above Q) X'.ι₀ (Z i.1) i k = 0) : (SlopeSelmerVanishes E χ Q (x 0) Z 0 → k ∈ Cob (twr X' X'.ι₀ (χ.comp E.φ))) ∧
      ∃ h ∈ Coc (twr X X.ι₀ χ), k ≡ h ∘ inc E [SMOD Cob ((twr X X.ι₀ χ).pull (inc E))] := by
  obtain ⟨h, e, P, mem⟩ := shapiro sp F.gen.1 (Bundle.level E.level Q).stable Set.subset_union_left (Set.union_subset_union E.sub₁ fun w h =>
    let ⟨i, g, e⟩ := mem_primes.1 h; mem_primes.2 ⟨i.1, inc E g * sg E ^ i.2.1, (mul_smul _ _ _).trans e⟩) m
  have sl (i a) : slope X Q X.ι₀ (Z a) a (h i) = 0 := by
    have l := ls.ln a
    let φ := (Z a).1 • val (K := X'.K) (X.rows X.ι₀ Q a) (Q a).φ + (Z a).2 • val (X.rows X.ι₀ Q a) (Q a).τ
    have eq (h : _) : φ (h ∘ inc E) = slope X Q X.ι₀ (Z a) a h := by simp [φ, slope_apply, val_apply, inc_inK E l.φ_mem, inc_inK E l.τ_mem]
    refine (eq _).symm.trans (P φ.ker (fun k ⟨t, e⟩ => ?_) (fun j => ?_) i)
    · rw [show k = (fun g => twr X X.ι₀ χ g *ᵥ t - t) ∘ inc E from funext e, LinearMap.mem_ker, eq, slope_apply, sf_eq_zero_of_mem_coboundaries ls.lines ⟨t, fun _ => rfl⟩]; simp
    have e1 : inK _ (E.above Q (a, j)).φ = _ := inK_conj E l.φ_mem (sg E ^ j.1)
    have e2 : inK _ (E.above Q (a, j)).τ = _ := inK_conj E l.τ_mem (sg E ^ j.1)
    have ln := twistedRep_isLineMat X' X'.ι₀ (χ.comp E.φ) (ls.above.frob (a, j))
    obtain ⟨c, hc⟩ : ∃ c : C, X.rows X.ι₀ Q a ᵥ* twr X X.ι₀ χ (sg E ^ j.1)⁻¹ = c • X'.rows X'.ι₀ (E.above Q) (a, j) :=
      ⟨_, row_eq ln ln.exists_fixed.choose_spec.1 (by rw [twistedRep_comp_eq_pull, e1]; apply isLineMat_cj; rw [inc_inK E l.φ_mem]; exact twistedRep_isLineMat X _ _ l.pv.1)⟩
    have := s (a, j)
    simp only [slope_apply, sf_inl_eq_dotProduct, sf_inr_eq_dotProduct, e1, e2] at this
    simp only [LinearMap.mem_ker, φ, LinearMap.add_apply, LinearMap.smul_apply, val_apply, tr_apply, dotProduct_mulVec, hc, smul_dotProduct, smul_eq_mul]
    linear_combination c * this
  have (i) (d : SlopeSelmerVanishes E χ Q (x i) Z i) : h i ∘ inc E ∈ Cob ((twr X X.ι₀ χ).pull (inc E)) := (d _ (mem i) (sl i)).imp fun t e g => by simp [e]
  have e : k - h 0 ∘ inc E ∈ Cob ((twr X X.ι₀ χ).pull (inc E)) := by
    rw [e, ← Finset.sum_erase_eq_sub (f := (h · ∘ inc E)) (Finset.mem_univ 0)]
    exact sum_mem fun i m => this i (d i (Finset.ne_of_mem_erase m))
  exact ⟨fun d => twistedRep_comp_eq_pull E ▸ (Submodule.sub_mem_iff_left _ (this 0 d)).1 e, h 0, reducedRepTwist_pow_zero (E := E) ▸ (mem 0).1.1.2, SModEq.sub_mem.2 e⟩

theorem bases {o} (g : ∀ i, ∃ Γ, IsGreenFunctionAt E χ Q o i (x i) Γ) : Base X χ Q (x 0) ∧ Base X' (χ.comp E.φ) (E.above Q) x' :=
  have d (i : Fin p) : SlopeSelmerVanishes E χ Q (x i) (fun _ => (1, 0)) i := (g i).elim fun _ g => g.dead (by simp) (by simp)
  ⟨⟨F.gen, fun k => by simpa [Site.Z] using sp.mem 0 k, sp.indep 0, ls.lines, fun h m f =>
    (d 0).low h (sel_iff_mem_sel_twistedRep.1 m) fun i => by simpa [slope_apply, Charts.sel] using f i⟩, F.gen', sp.mem', sp.indep', ls.above, fun h m f =>
    (descend F ls sp (fun i _ => d i) (sel_iff_mem_sel_twistedRep.1 m) fun i => by simpa [slope_apply, Charts.sel] using f i).1 (d 0)⟩
end

theorem ascends {ρ} {B : S.Blocks} {B' : S'.Blocks} {Δ : X.Kur B} {Δ' : X'.Kur B'} {M : S.Comp ρ} {M' : S'.Comp ρ} (art : E.Artin Δ Δ')
    (L : B.Laws) (L' : B'.Laws) (t : Δ.IsSelmerProportional M) (t' : Δ'.IsSelmerProportional M') : E.Ascends M M' := by
  intro χ F w hw ind
  obtain ⟨x, x', rfl, sp, art⟩ := art χ F w hw ind
  refine ⟨x, x', rfl, sp, ?_⟩
  obtain e | lt := (good_le E χ M M' (x 0) x').eq_or_lt
  · exact fun m h => let ⟨w, a, w', b, e, c⟩ := e.ge h; ⟨w, a, w', b, congrFun e, c⟩
  exfalso
  obtain _ | ⟨⟨j⟩⟩ := isEmpty_or_nonempty ν
  · exact lt.ne (Subsingleton.elim _ _)
  obtain ⟨y, hy, iy, same, ne⟩ := exists_other F.gen j hw ind
  obtain ⟨y', sp', art⟩ := art y hy iy same
  obtain ⟨γ, v⟩ := exists_isSplitPivot E
  obtain ⟨n, _, Q, o, Γ, ls, ne, gr, out⟩ := exists_choice F v sp sp' ne lt
  have := Classical.decEq n
  have gy (i : Fin p) : ∃ c ≠ Γ (some 0), IsGreenFunctionAt E χ Q o i (update x 0 y i) c := by
    rcases eq_or_ne i 0 with rfl | h
    · rw [update_self]; exact ⟨_, ne none (by simp), gr none⟩
    · rw [update_of_ne h]; exact ⟨_, ne (some i) (by simpa), gr (some i)⟩
  obtain ⟨a, a'⟩ := bases F ls sp fun i => ⟨_, gr (some i)⟩
  obtain ⟨b, b'⟩ := bases F ls sp' fun i => (gy i).imp fun _ h => h.2
  obtain ⟨z, hz, zero⟩ : ∃ z, 𝐫 z = -Γ (some 0) ∧ form (Δ.D Q χ (x 0)) (tilt o z) = 0 := by
    obtain ⟨g, m, f, e⟩ := a.greens L t
    have m := raise E (reduction_mem_sel F.gen hw (m o))
    rw [← reducedRepTwist_pow_zero (E := E)] at m
    refine ⟨-sf _ Q (X.rows X.ι Q) (g o) (.inl o), ?_, ?_⟩
    · simpa [-sf_inl_eq_dotProduct, -sf_inr_eq_dotProduct, sf_reduction, f] using (gr (some 0) _ m fun i h => by simp [-sf_inr_eq_dotProduct, sf_reduction, f, h]).1
    · rw [e, det_eq_zero_of_column_eq_zero o fun i => by by_cases h : i = o <;> simp [-sf_inr_eq_dotProduct, slope_apply, tilt, f, h], mul_zero]
  have d (i : Fin p) : SlopeSelmerVanishes E χ Q (update x 0 y i) (fun a => (tilt o z a).map 𝐫 𝐫) i := (gy i).elim fun c g =>
    g.2.dead (fun a h => by simp [tilt, h]) (by simpa [tilt, hz, neg_add_eq_zero] using g.1.symm)
  have u := b.isUnit_form L t (d 0).low
  rw [update_self] at u
  obtain ⟨h, m, sl, un, k, hk, e⟩ := relation F v ls L L' t t' a a' hy sp'.mem' (art _) zero u
    (b'.isUnit_form L' t' fun k m s => (descend F ls sp' (fun i _ => d i) m s).1 (d 0))
  obtain ⟨w, g, c⟩ := good_of F hw sp.mem' m (fun j => (hk j).1) (fun j => (descend F ls sp (fun i h => update_of_ne h y x ▸ d i)
    (reduction_mem_sel F.gen' sp.mem' (hk j).1) fun i => by rw [slope_cochainReduction, (hk j).2, map_zero]).2) e
  refine (CrystallineBlocks.isUnit_iff C).1 un ((sf_reduction _ _).symm.trans (out _ (raise E (reduction_mem_sel F.gen hw m)) (fun i ne => ?_) w g c))
  rw [sf_reduction]
  simpa [slope_apply, tilt, ne] using congrArg 𝐫 (sl i)

end ArtinSoluble.L.Crys.CrystallineAscent
