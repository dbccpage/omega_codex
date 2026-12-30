import Gln.ArtinConjecture.AllFields.PatchedComplexes.BruhatCochains.SimpleRoot
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.Tm
open Cx Ch Cx.Lc Cx.HeckeOperators Cx.Ind Function
open Cx.BorelIwasawa hiding dg
variable {p N : ℕ} [Fact p.Prime] {K R W σ : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  [AddCommGroup σ] [Module R σ] {X : Side p K} {S T : Set (Pl K)} {v : Pl K} {δ : Fin N → (Af K)ˣ →* Rˣ}

variable (N v) in
abbrev LocalGeneralLinear₃ : Type := GL (Fin N) (v.adicCompletion K)

macro "at_place" v:term : tactic => `(tactic| exact ext_at $v (by simp [mul_assoc]) (by simp +contextual [mul_assoc]))

theorem part_swap (S T : Set (Pl K)) (a : GA K N) : part S (part T a) = part T (part S a) := by rw [part_part, part_part, Set.inter_comm]

theorem part_mem_stb {h : GA K N} (m : h ∈ standardFlagStabilizer p N S) (T : Set (Pl K)) : part T h ∈ standardFlagStabilizer p N S := by
  rw [mem_stb_iff_part_mem, part_swap S, part_swap Sᶜ]; exact ⟨part_mem_borel m.1 _, part_mem_cong _ m.2⟩

theorem exists_chi_part_compl_eq (e : ∀ w ≠ v, w ∈ S ↔ w ∈ T) {h : GA K N} (m : part {v}ᶜ h ∈ standardFlagStabilizer p N S) : ∃ m', chi X T δ ⟨part {v}ᶜ h, m'⟩ = chi X S δ ⟨_, m⟩ := by
  have a : T ∩ {v}ᶜ = S ∩ {v}ᶜ := Set.ext fun w => and_congr_left fun n => (e w n).symm
  have b : Tᶜ ∩ {v}ᶜ = Sᶜ ∩ {v}ᶜ := Set.ext fun w => and_congr_left fun n => (e w n).symm.not
  have m' : part {v}ᶜ h ∈ standardFlagStabilizer p N T := by simpa only [mem_stb_iff_part_mem, part_part, a, b] using m
  have t := isTri_part X (isTri_tor X ⟨_, m.1⟩) {v}ᶜ
  generalize tor X _ = τ at t
  rw [part_swap _ S, part_part {v}ᶜ, Set.inter_self] at t
  refine ⟨m', ?_⟩
  rw [chi_eq X (h := ⟨_, m⟩) t, chi_eq X (h := ⟨_, m'⟩) (t := fun i => part {v}ᶜ (τ i)) (by simpa only [part_part, a] using t)]
  simp only [wt_apply, part_part, a]

variable (X S v δ) in
def Off (e : GA K N → W) : Prop := IsInd ((chi X S δ).comp ((part {v}ᶜ).subgroupComap (standardFlagStabilizer p N S))) e

variable (X S δ) in
structure At (q : LocalGeneralLinear₃ N v → W) : Prop where
  eqv : ∀ b m g, q (g * b) = chi X S δ ⟨put v b, m⟩ • q g
  lc : IsLocallyConstant q
  cpt : ∃ C, IsCompact C ∧ ∀ g, q g ≠ 0 → ∃ b, put v b ∈ standardFlagStabilizer p N S ∧ put v (g * b) ∈ C

def tensorAt₂ (e : GA K N → R) (q : LocalGeneralLinear₃ N v → W) (a : GA K N) : W := e a • q (evG v a)

theorem Off.level {F : GA K N → W} (h : Off X S v δ F) (e : ∀ w ≠ v, w ∈ S ↔ w ∈ T) : Off X T v δ F := by
  refine ⟨fun a b => ?_, h.2, h.3.imp fun C k => ⟨k.1, fun a n => let ⟨b, c⟩ := k.2 a n; ⟨⟨b, (exists_chi_part_compl_eq (X := X) (δ := δ) e b.2).1⟩, c⟩⟩⟩
  obtain ⟨m, k⟩ := exists_chi_part_compl_eq (X := X) (δ := δ) (fun w n => (e w n).symm) b.2
  exact (h.1 a ⟨b, m⟩).trans (congrArg (· • F a) k)

theorem Off.put {F : GA K N → W} (h : Off X S v δ F) (a g) : F (a * put v g) = F a := by
  have e : part {v}ᶜ (HeckeOperators.put v g) = 1 := by at_place v
  refine (h.1 a ⟨HeckeOperators.put v g, Subgroup.mem_comap.2 (e ▸ one_mem _)⟩).trans (.trans (congrArg (· • F a) ?_) (one_smul Rˣ _))
  exact (congrArg (chi X S δ) (Subtype.ext e)).trans (map_one _)

theorem Off.tensorAt_mem_principalSeries {e : GA K N → R} {q : LocalGeneralLinear₃ N v → W} (h : Off X S v δ e) (k : At X S δ q) : tensorAt₂ e q ∈ X.ps W S δ := by
  obtain ⟨C, c, hC⟩ := h.3
  obtain ⟨C', c', hC'⟩ := k.3
  refine (mem_ps X).2 ⟨fun a b => ?_, h.2.comp₂ (k.2.comp_continuous (continuous_evalGL v)) (· • ·), _, (c.image (continuous_part {v}ᶜ)).mul c', fun a n => ?_⟩
  · have m : HeckeOperators.put v (evG v b) ∈ standardFlagStabilizer p N S := put_evG_eq_part_singleton b.1 ▸ part_mem_stb b.2 _
    have s : b = ⟨_, part_mem_stb b.2 {v}ᶜ⟩ * ⟨_, m⟩ := Subtype.ext (by at_place v)
    rw [tensorAt₂, map_mul, k.1 _ m, h.1 a ⟨b, part_mem_stb b.2 _⟩, congrArg (chi X S δ) s, map_mul, smul_smul_smul_comm]; rfl
  · obtain ⟨x, hx⟩ := hC a (left_ne_zero_of_smul n)
    obtain ⟨b, m, hb⟩ := hC' _ (right_ne_zero_of_smul n)
    exact ⟨⟨_, mul_mem (Subgroup.mem_comap.1 x.2) m⟩, _, ⟨_, hx, rfl⟩, _, hb, by at_place v⟩

variable {f : GA K N → W}

theorem at_slice (m : f ∈ X.ps W S δ) (a) : At X S δ fun g => f (a * put v g) := by
  obtain ⟨e, lc, C, c, h⟩ := (mem_ps X).1 (coef_left m a)
  refine ⟨fun b m g => by rw [map_mul]; exact e _ ⟨_, m⟩, lc.comp_continuous (BruhatCochains.continuous_localEmbedding₄ ..), _, c.image (continuous_part {v}), fun g n => ?_⟩
  obtain ⟨b, k⟩ := h _ n
  exact ⟨evG v b, put_evG_eq_part_singleton b.1 ▸ part_mem_stb b.2 _, _, k, by at_place v⟩

variable (X S δ) in
structure IsAt (j : σ →ₗ[R] LocalGeneralLinear₃ N v → W) : Prop where
  inj : Injective j
  iff : ∀ q, At X S δ q ↔ ∃ m, j m = q

variable {j : σ →ₗ[R] LocalGeneralLinear₃ N v → W}

variable (j) in
def flat : (GA K N → σ) →ₗ[R] GA K N → W := .pi fun a => .proj (evG v a) ∘ₗ j ∘ₗ .proj a

theorem flat_apply (F a) : flat j F a = j (F a) (evG v a) := rfl

theorem flat_smul (e : GA K N → R) (m) : flat j (e · • m) = tensorAt₂ e (j m) := funext fun a => by simp [flat_apply, tensorAt₂]

theorem IsAt.curry (h : IsAt X S δ j) (m : f ∈ X.ps W S δ) : ∃ F, Off X S v δ F ∧ flat j F = f := by
  choose F e using fun a => (h.2 _).1 (at_slice m (part {v}ᶜ a))
  obtain ⟨eqv, -, C, c, hC⟩ := (mem_ps X).1 m
  refine ⟨F, ⟨fun a b => h.1 (funext fun g => ?_), lc_of_smooth ?_, C, c, fun a n => ?_⟩, funext fun a => ?_⟩
  · rw [j.map_smul_of_tower, e, e]
    exact (congrArg f (by at_place v)).trans (eqv (part {v}ᶜ a * put v g) ⟨_, b.2⟩)
  · exact (((continuous_part {v}ᶜ).tendsto' 1 1 (map_one _)).eventually m.2.2.1).mono fun x k a => h.1 (by simp only [e, map_mul, mul_assoc, k])
  · obtain ⟨g, n⟩ := ne_iff.1 (h.1.ne n)
    rw [e, map_zero] at n
    obtain ⟨b, k⟩ := hC _ n
    exact ⟨⟨a⁻¹ * (part {v}ᶜ a * put v g * b), Subgroup.mem_comap.2 (by convert part_mem_stb b.2 {v}ᶜ using 1; at_place v)⟩, by rwa [mul_inv_cancel_left]⟩
  · rw [flat_apply, e]; exact congrArg f (by at_place v)

variable (X v) in
theorem off_basis (h : IsChar p S δ) (Z : Set (GA K N)) : ∃ (ι : Type) (e : ι → GA K N → R), (∀ k, Off X S v δ (e k)) ∧
    ∀ (W : Type) [AddCommGroup W] [Module R W], (∀ w : ι →₀ W, (∀ a ∈ Z, comb e w a = 0) → w = 0) ∧
      ∀ F : _ → W, Off X S v δ F → ∃ w, ∀ a ∈ Z, comb e w a = F a := by
  unfold Off
  have c : Continuous (part {v}ᶜ : GA K N →* GA K N) := continuous_part _
  generalize (part {v}ᶜ : GA K N →* GA K N) = φ at c
  obtain ⟨ι, e, a, -, b⟩ := (tower (N := N) (K := K)).exists_basis (H := (standardFlagStabilizer p N S).comap φ) (χ := (chi X S δ).comp (φ.subgroupComap _))
    ((isClosed_stb_coe (p := p) (N := N) (S := S)).preimage c) ((chi_smooth X h).comp_continuous (f := φ.subgroupComap _) (continuous_induced_rng.2 (c.comp continuous_subtype_val))) ∅ Z
  exact ⟨ι, e, a, fun W _ _ => ⟨(b W).1, fun F k => (b W).2 F k (by simp)⟩⟩

theorem IsAt.span (h : IsAt X S δ j) (c : IsChar p S δ) (m : f ∈ X.ps W S δ) {P : (GA K N → W) → Prop} (zero : P 0) (add : ∀ f g, P f → P g → P (f + g))
    (ten : ∀ (e : GA K N → R) m, Off X S v δ e → P (tensorAt₂ e (j m))) : P f := by
  obtain ⟨ι, e, a, b⟩ := off_basis X v c .univ
  obtain ⟨F, o, rfl⟩ := h.curry m
  obtain ⟨w, k⟩ := (b σ).2 F o
  rw [← funext (k · trivial), ← w.sum_single, map_finsuppSum, map_finsuppSum]
  exact Finset.sum_induction _ P add zero fun i _ => by simpa only [comb_single, flat_smul] using ten _ _ (a i)

theorem sum_of_stalks {Γ I : Type} [Group Γ] {Φ : Sys R Γ I W} (val : Φ.Valid) {T : Set (List I)} (ne : [] ∉ T) (h : ∀ s, s ≠ [] → ∃! γ, s.map (Φ.act γ) ∈ T)
    {ι : T → Type} (c : ∀ s, (ι s →₀ σ) →ₗ[R] W) (mem : ∀ (s : T) w, c s w ∈ Φ.sub s) (inj : ∀ (s : T) w, c s w ∈ Φ.null s → w = 0)
    (su : ∀ s : T, ∀ f ∈ Φ.sub s, ∃ w, c s w - f ∈ Φ.null s) : ∃ E : (Sigma ι →₀ σ) ≃ₗ[R] Φ.Ch, ∀ b m, E (.single b m) = Φ.of b.1 (c _ (.single b.2 m)) := by
  obtain ⟨E, e⟩ := val.exists_equiv T ne h
  have ex (s : T) : ∃ L : (ι s →₀ σ) ≃ₗ[R] Φ.Stalk s, ∀ w, L w = Submodule.Quotient.mk ⟨_, mem s w⟩ :=
    ⟨.ofBijective (Submodule.mkQ _ ∘ₗ (c s).codRestrict _ (mem s))
      ⟨(injective_iff_map_eq_zero _).2 fun w z => inj s w ((Submodule.Quotient.mk_eq_zero ((Φ.null s).comap (Φ.sub s).subtype)).1 z),
      (Submodule.mkQ_surjective _).forall.2 fun f => (su s f f.2).imp fun _ k => (Submodule.Quotient.eq _).2 k⟩, fun _ => rfl⟩
  choose L l using ex
  refine ⟨sigmaFinsuppLequivDFinsupp R ≪≫ₗ DFinsupp.mapRange.linearEquiv L ≪≫ₗ E, fun b m => (congrArg E ?_).trans (e b.1 ⟨_, mem _ (.single b.2 m)⟩)⟩
  change DFinsupp.mapRange (fun s => L s) (fun _ => map_zero _) (sigmaFinsuppEquivDFinsupp (.single b m)) = _
  rw [sigmaFinsuppEquivDFinsupp_single, DFinsupp.mapRange_single, l]; rfl

theorem exists_sum (c : IsChar p S δ) {S₀ A} (hv : v ∉ S₀) (hA : X.IsSupp S₀ A) : ∃ (B : Type) (s : B → List (SubspaceFlagVertex K N)) (e : B → GA K N → R),
    (∀ b, Off X S v δ (e b)) ∧ ∀ {T} {W σ : Type} [AddCommGroup W] [Module R W] [AddCommGroup σ] [Module R σ] {j : σ →ₗ[R] LocalGeneralLinear₃ N v → W}, IsAt X T δ j →
      (∀ w ≠ v, w ∈ S ↔ w ∈ T) → ∃ E : (B →₀ σ) ≃ₗ[R] (X.ord T δ A W).Ch, ∀ b m, E (.single b m) = Sys.of _ (s b) (tensorAt₂ (e b) (j m)) := by
  obtain ⟨U, ne, rep⟩ := (X.valid_sys : (X.ord S δ A R).Valid).exists_reps
  choose ι e o h using fun s : U => off_basis X v c (X.alive A s.1)
  refine ⟨Sigma ι, (·.1), fun b => e _ b.2, fun _ => o .., fun {T W σ _ _ _ _ j} k eq => ?_⟩
  simpa only [LinearMap.comp_apply, comb_single, flat_smul] using sum_of_stalks (Φ := X.ord T δ A W) X.valid_sys ne rep (fun s => flat j ∘ₗ comb (e s))
    (fun s w => by
      rw [← w.sum_single, map_finsuppSum]
      simp only [LinearMap.comp_apply, comb_single, flat_smul]
      exact sum_mem fun i _ => ((o s i).level eq).tensorAt_mem_principalSeries ((k.2 _).2 ⟨_, rfl⟩))
    (fun s w z => (h s σ).1 w fun a al => k.1 (funext fun g => by
      obtain ⟨g, rfl⟩ := mul_left_surjective (evG v a) g
      simpa [flat_apply, comb_apply, (o s _).put] using z (a * put v g) fun F sh => allows_mul_put X hv hA (al F sh) _))
    fun s f m => by
      obtain ⟨F, o, rfl⟩ := k.curry m
      exact ((h s σ).2 F (o.level fun w n => (eq w n).symm)).imp fun w z a al => sub_eq_zero.2 (congrArg (j · (evG v a)) (z a al))

end ArtinAllFields.Tm
