import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.FaceDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Unobstructedness
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.ThetaRules
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.HeckeEigenline
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Correspondence
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Weights.PatchedComplexSupport
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.ProductFormula₂
open ArtinSoluble.CA IsLocalRing Filter
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W k k' : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Field k] [Field k'] {D : Setting p} {A : D.Cls} {n b : ℕ} {S T : D.K.Lev} {𝔱 : ComplexChoices W D}
  {𝔶 : Ideal (𝒰 (OO W) D.K n)} {C : Cut n}
open MC MC.LValueAlgebra
open Module (finrank)

section
variable {ι H V : Type} [AddCommGroup H] [Module k H] [AddCommGroup V] [Module k V] (fd : FiniteDimensional k H)
include fd
theorem finite_inf (E : ι → Submodule k H) : ∃ s : Finset ι, ∀ i, s.inf E ≤ E i := Finset.exists_inf_le E

theorem lift_eig (u : ι → Module.End k H) (c : ∀ a b, Commute (u a) (u b)) (π : H →ₗ[k] V) (y : V) (N : Submodule k H) (st : ∀ a, ∀ x ∈ N, u a x ∈ N ∧ π (u a x) = 0)
    (m : y ∈ N.map π) : ∃ x ∈ N, π x = y ∧ ∀ a, ∃ r : ℕ, (u a ^ r) x = 0 := by
  induction N using WellFoundedLT.induction with | _ N ih
  obtain ⟨x, m, e⟩ := m
  by_cases! h : ∀ a, ∃ r : ℕ, (u a ^ r) x = 0
  · exact ⟨x, m, e, h⟩
  obtain ⟨a, h⟩ := h
  obtain ⟨r, eq⟩ := WellFoundedLT.antitone_chain_condition (f := fun r : ℕ => N.map (u a ^ r)) (antitone_nat_of_succ_le fun r _ ⟨z, m, e⟩ => ⟨_, (st a z m).1, e⟩)
  obtain ⟨z, mz, ez⟩ := (eq (r + 1) r.le_succ).le ⟨x, m, rfl⟩
  refine (ih (N ⊓ LinearMap.ker (u a ^ r)) (inf_lt_left.2 fun le => h r (le m)) (fun b x m => ⟨⟨(st b x m.1).1, ?_⟩, (st b x m.1).2⟩)
    ⟨x - u a z, ⟨N.sub_mem m (st a z mz).1, LinearMap.sub_mem_ker_iff.2 ez.symm⟩, by simp [e, (st a z mz).2]⟩).imp fun _ h => ⟨h.1.1, h.2⟩
  exact (LinearMap.congr_fun ((c a b).pow_left r) x).trans ((congrArg (u b) m.2).trans (map_zero _))
end

theorem sub_scalar {Y : ArtinAllFields.OperatorCalculus.Cx k} {L ι V : Type} [AddCommGroup V] [Module k V] {op : L → _} {ρ : L → Module.End k V} (h : Sub Y op ρ) (fd : ∀ d, FiniteDimensional k (Y.homology d))
    {U : ι → CategoryTheory.End Y} (c : ∀ a b, Commute (U a) (U b)) (t : ι → k) (e : ∀ a, ∃ l, op l = U a ∧ ρ l = t a • 1) (l) {θ : k}
    (sc : ∀ d, ∀ v ∈ Sh.genEig Y U t d, GeneralisedEigenspace₂.hm d (op l) v = θ • v) : ρ l = θ • 1 := LinearMap.ext fun y => by
  obtain ⟨j, N, π, su, h⟩ := h
  replace h (l x) (m : x ∈ N) : GeneralisedEigenspace₂.hm j (op l) x ∈ N ∧ π (GeneralisedEigenspace₂.hm j (op l) x) = ρ l (π x) := h l x m
  obtain ⟨x, m, rfl, g⟩ := lift_eig (fd j) (fun a => GeneralisedEigenspace₂.hm j (U a) - t a • 1)
    (fun a b => (((c a b).map (GeneralisedEigenspace₂.hm j)).sub_left ((Commute.one_left _).smul_left _)).sub_right ((Commute.one_right _).smul_right _)) π y N (fun a x m => by
      obtain ⟨l, e, r⟩ := e a
      rw [← e]; exact ⟨N.sub_mem (h l x m).1 (N.smul_mem _ m), by simp [(h l x m).2, r]⟩) (su.ge trivial)
  rw [← (h l x m).2, sc j x ((Submodule.mem_iInf _).2 fun a => (Module.End.mem_maxGenEigenspace ..).2 (g a)), π.map_smul]; rfl

theorem mem_genEig {Y : ArtinAllFields.OperatorCalculus.Cx k} {ι : Type} {U : ι → (Y ⟶ Y)} {t t' : ι → k} {d} {x : Y.homology d} (ne : x ≠ 0) (h : ∀ a, (HomologicalComplex.homologyMap (U a) d).hom x = t' a • x) :
    x ∈ Sh.genEig Y U t d ↔ ∀ a, t' a = t a := (Submodule.mem_iInf _).trans <| forall_congr' fun a =>
  have m := Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.2 (h a))
  ⟨fun m' => by_contra fun no => ne ((Module.End.disjoint_genEigenspace _ no ⊤ ⊤).le_bot ⟨m, m'⟩), fun e => e ▸ m⟩

theorem fibre_int {R : Type} [CommRing R] [IsCNL R] {Y : ArtinAllFields.OperatorCalculus.Cx R} {Y' : ArtinAllFields.OperatorCalculus.Cx k} {f} {ρ : CategoryTheory.End Y →+* CategoryTheory.End Y'} (h : GeneralisedEigenspace₂.Fibre f ρ)
    (bt : ∃ r, Sh.Betti 1 Y r) (bd : ∃ b, ∀ i > b, Subsingleton (Y.X i)) {j x} (ne : x ≠ 0) {U U'} (e : ρ U = U') {θ : k} (eg : GeneralisedEigenspace₂.hm j U' x = θ • x) : f.IsIntegralElem θ := by
  let := f.toAlgebra
  obtain ⟨N, fg, h⟩ := h.bounded bt.choose_spec bd ne
  refine IsIntegral.of_mem_of_fg (Algebra.adjoin R {θ}) (fg.of_le ?_) θ (Algebra.subset_adjoin rfl)
  rw [Algebra.adjoin_eq_span, ← Submonoid.powers_eq_closure, Submodule.span_le]
  rintro _ ⟨m, rfl⟩
  exact (h (U ^ m) _ (by rw [map_pow, map_pow, e]; exact Module.End.HasEigenvector.pow_apply ⟨Module.End.mem_eigenspace_iff.2 eg, ne⟩ m)).1

seal Sh.Num.cx Sh.Num.op Sh.Num.sharp
variable (𝔣 : Frame W n S) (𝔫 : Sh.Num D.K) {V : Set D.K.Prime} {Λ : Type} [CommRing Λ] [IsCNL Λ] [Algebra ℤ_[p] Λ]

def MultiplicityBoundedOn (V : Set D.K.Prime) (e : Sh.Eig n S Λ) (𝔭 : Ideal Λ) : Prop := ∀ s : Finset ℤ, ∑ d ∈ s, 𝔫.mult ⊥ V e 𝔭 d ≤ 2 ^ Sh.codim n S

theorem MultiplicityBoundedOn.finite {e : Sh.Eig n S Λ} {𝔭 : Ideal Λ} [𝔭.IsPrime] (h : MultiplicityBoundedOn 𝔫 V e 𝔭) (dp : S.IsDeep) (sm : ¬ IsUnit (p : Λ) ∧ e.Small) (h0 : (p : Λ) ∉ 𝔭) :
    ∃ X ⊆ V \ S.primes, X.Finite ∧ MultiplicityBoundedOn 𝔫 X e 𝔭 := by
  obtain ⟨Y, T, m⟩ := 𝔫.exists_model (𝒜 := ⊥) (.inl rfl) dp sm.1 sm.2
  obtain ⟨L, _, g, rfl⟩ := Sh.HomotopyMultiplicities.exists_field 𝔭
  obtain ⟨s, pf⟩ := m.perf
  have fd := Sh.HomotopyMultiplicities.finite_homology (pf.coeff (ArtinAllFields.OperatorCalculus.tens g)) h0
  choose X le using fun d => finite_inf (fd d).1 fun a : (V \ S.primes : Set _) × ℕ =>
    Module.End.maxGenEigenspace (HomologicalComplex.homologyMap ((ArtinAllFields.OperatorCalculus.tens g).cx.map (T (a.1, a.2))) d).hom (g ((e.hecke a.1).coeff a.2))
  refine ⟨(fun a : (V \ S.primes : Set _) × ℕ => a.1.1) '' ↑(s.support.biUnion X), Set.image_subset_iff.2 fun a _ => a.1.2, (Finset.finite_toSet _).image _,
    fun t => (Finset.sum_le_sum fun d _ => ?_).trans (h t)⟩
  rw [m.mult_eq, m.mult_eq]
  have := (fd d).1
  by_cases z : s d = 0
  · exact (Submodule.finrank_le _).trans ((fd d).2.trans (z.trans_le (Nat.zero_le _)))
  exact Submodule.finrank_mono (le_iInf fun a => le_trans (Finset.le_inf fun a m =>
    iInf_le_of_le (⟨a.1, ⟨a, Finset.mem_biUnion.2 ⟨d, Finsupp.mem_support_iff.2 z, m⟩, rfl⟩, a.1.2.2⟩, a.2) (by exact le_rfl)) (le d a))

theorem η_mem {v : TamePrime D.K} (no : v.1 ∉ S.primes) (i) : (uT (OO W) D.K n).η v i ∈ rel₀ (OO W) n S := by
  simp only [rel₀, Ser.cut, Ideal.mem_iInf]
  intros; rename_i h; exact congrFun (h.2 v no) i

theorem part_loc (V) (v : S.primes) (g) : S.part V (S.loc v.1.place g) = if v ∈ V then S.loc v.1.place g else 1 := S.ext_proj fun u => by
  rw [S.proj_part, apply_ite (S.proj u), map_one]
  obtain rfl | ne := eq_or_ne u v
  · congr
  · simp [S.loc_place, S.proj_incl_of_ne (Subtype.coe_ne_coe.2 ne)]

theorem toH_congr_of_loc_eq {M : Type} [CommGroup M] {f : T.H →* M} {g : S.H →* M} (h : ∀ (v : WildPrime D.K) (a : Gal.Dec v.1), f (T.loc v.1.place a.1) = g (S.loc v.1.place a.1)) (a) :
    f (𝔫.toH T a) = g (𝔫.toH S a) := by
  obtain ⟨x, m, e⟩ := T.exists_prod_loc (𝔫.lim T fun _ => a)
  rw [show 𝔫.toH S a = T.mapH S le_rfl (𝔫.toH T a) by simp only [Sh.FixedFieldPlaces.wildPartLimit_apply, 𝔫.map_lim_eq_lim_part, ArtinAllFields.Cx.part_part, fun m => Set.inter_eq_right.2 (𝔫.isLev T m).wild],
    Sh.FixedFieldPlaces.wildPartLimit_apply, Sh.WeightEigenvalues.lim_wild 𝔫 fun _ => a]
  generalize 𝔫.lim T _ = y at e
  subst e
  simp only [map_prod, part_loc]
  refine Finset.prod_congr rfl fun v _ => ?_
  split_ifs with w
  · rw [Fld.Lev.levelNormHom_loc _ _ _ (T.mem_primes.1 v.2) (m v).2]; exact h ⟨v, w⟩ ⟨⟨_, (m v).2⟩, (m v).1⟩
  · simp only [map_one]

variable (c : 𝕋 (OO W) D.K n →+* Λ) [IsLocalHom c]

theorem MultiplicityBoundedOn.level {𝔭 : Ideal Λ} [𝔭.IsPrime] (h : MultiplicityBoundedOn 𝔫 (V \ T.primes) (eig 𝔣 c) 𝔭) (𝔣' : Frame W n T) (le : S ≤ T) (dp : S.IsDeep) (dp' : T.IsDeep) (r : rel₀ _ n S ≤ RingHom.ker c)
    (r' : rel₀ _ n T ≤ RingHom.ker c) : MultiplicityBoundedOn 𝔫 V (eig 𝔣' c) 𝔭 := fun s => by
  have η {S} (𝔣 : Frame W n S) (v : Sh.Tame S) : (eig 𝔣 c).η v = fun i => c ((uT _ D.K n).η ⟨v.1.1, v.2⟩ i) := by rw [Sh.SolutionCorrespondence.eig_datum]; exact funext fun i => congrArg c (𝔣.η v i)
  have σ {S} (𝔣 : Frame W n S) (v : Sh.Tame S) : (eig 𝔣 c).s v = fun i : Fin (n + 1) => c ((-1) ^ (i.1 + 1) * (uT _ D.K n).rev ⟨v.1.1, v.2⟩ (i + 1)) := by
    rw [Sh.SolutionCorrespondence.eig_datum]; exact funext fun i => congrArg c (𝔣.s v i)
  have δ {S} (𝔣 : Frame W n S) (r : rel₀ _ n S ≤ RingHom.ker c) (i) (v : WildPrime D.K) (a : Gal.Dec v.1) : ((eig 𝔣 c).δ i (S.loc v.1.place a.1)).1 = c ((uT _ D.K n).δ v a i) := by
    rw [Sh.SolutionCorrespondence.eig_datum]; exact (RingHom.sub_mem_ker_iff c).1 (r (𝔣.δ v a i))
  obtain ⟨m, hm⟩ := Nat.le.dest (Nat.mul_le_mul_left (n + 1) (Finset.card_le_card (s := S.primes) (t := T.primes) fun v m => T.mem_primes.2 (le (S.mem_primes.1 m))))
  refine (Finset.sum_le_sum fun d _ => 𝔫.mult_level dp (small 𝔣 c).1 (small 𝔣 c).2 (.inl rfl) dp' (small 𝔣' c).2
    ⟨le, fun v v' e => by simp only [η, σ, e, and_self], fun v no => (η ..).trans (funext fun i => r (η_mem no i))⟩
    (fun i => toH_congr_of_loc_eq 𝔫 fun v a => Units.ext ((δ 𝔣' r' i v a).trans (δ 𝔣 r i v a).symm)) (fun _ _ => by simp only [eig]) hm).trans ?_
  rw [Finset.sum_comm, show Sh.codim (n + 1) T = m + Sh.codim (n + 1) S by unfold Sh.codim; omega, pow_add, ← Nat.sum_range_choose m, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Finset.mul_sum]
  exact Nat.mul_le_mul_left _ (by simpa using h (s.map (addRightEmbedding (j : ℤ))))

theorem finrank_pt (dp : S.IsDeep) (φ : Λ →+* k) (V d) : finrank k (pt 𝔣 𝔫 (φ.comp c) V d) = 𝔫.mult ⊥ V (eig 𝔣 c) (RingHom.ker φ) d := by
  have := Fr.completeNoetherianLocal_powerSeries W (Fin 𝔣.r)
  have : IsNoetherianRing (OO 𝔣.Λ) := by cases Fr.isCNL_ultrapower 𝔣.Λ; assumption
  have := (Fr.isCNL_ultrapower 𝔣.Λ).isLocalRing
  have := Fr.isCNL_ultrapower 𝔣.Λ
  rw [← part_eq, ← LValueAlgebra.eig_map]
  refine (same 𝔣 𝔫 (φ.comp c) fun _ a => finrank k (𝔫.heckePart V a ((eig 𝔣 c).map φ).hecke d)).symm.trans ?_
  generalize e : (φ.comp c).comp 𝔣.x = x
  obtain rfl : (φ.comp (c.comp 𝔣.ι)).comp (Sh.lim 𝔣.Λ) = x := e
  exact 𝔫.mult_eq (A := OO 𝔣.Λ) (x := Sh.lim 𝔣.Λ) dp (small 𝔣 c).1 (small 𝔣 c).2 (.inl rfl) (Sh.isLim_lim _) (𝔣.small.ok dp (p_Λ 𝔣)) (c.comp 𝔣.ι) (.id Λ) ⟨fun _ _ => rfl, rfl, rfl⟩ φ

theorem fac {R B B' : Type} [CommRing R] [CommRing B] [CommRing B'] {q : R →+* B} (h : Function.Surjective q) {f : R →+* B'} (l : RingHom.ker q ≤ RingHom.ker f) :
    ∃ φ : B →+* B', φ.comp q = f := ⟨_, q.liftOfRightInverse_comp _ (Function.rightInverse_surjInv h) ⟨f, l⟩⟩

theorem std_zero (Z) : ({ zero := Z } : Cond D.K).Std n (n + 1) := ⟨fun _ i l => (if_neg (by omega)).symm, nofun⟩

variable (A 𝔶) in
def SimpleAt : Prop := IsBase A 𝔶 ∧ ∀ᶠ S in high A, ∀ (𝔣 : Frame W n S) 𝔫, MC.Simple 𝔣 𝔫 (hecke (Cond.locus {} 𝔶 S))

theorem exists_finite_eventually_pt_eq (y : SimpleAt A 𝔶) : ∃ V : Set D.K.Prime, V.Finite ∧ ∀ᶠ S in high A, ∀ (𝔣 : Frame W n S) (k : Type) [Field k] (g : _ →+* k),
    RingHom.ker g = hecke (Cond.locus {} 𝔶 S) → ∀ d, pt 𝔣 𝔫 g .univ d = pt 𝔣 𝔫 g V d := by
  have all := y.2.and (high_le (y.1.eventually_isUnobstructed.and far_isLevel))
  obtain ⟨S, si, U, lev, dp⟩ := all.exists
  have 𝔣 : Frame W n S := Classical.arbitrary _
  replace si := si 𝔣 𝔫
  obtain ⟨Λ₀, _, _, _, _, c₀, l₀, -, k₀⟩ := si.exists_ring
  obtain ⟨V, sub, fin, few⟩ := MultiplicityBoundedOn.finite 𝔫 ((si.mult _ c₀ l₀ k₀).2 _ ample) dp (small 𝔣 c₀) fun z => si.char (k₀.le ((map_natCast c₀ p).trans z))
  refine ⟨V, fin, ?_⟩
  filter_upwards [all, high_le (far_ge lev)] with T ⟨si', U', lev', dp'⟩ le 𝔣' k _ g kg d
  replace si' := si' 𝔣' 𝔫
  obtain ⟨Λ, _, _, _, _, c, l, su, kc⟩ := si'.exists_ring
  have lJ : hecke (Cond.locus {} 𝔶 T) ≤ RingHom.ker c₀ := (Ideal.comap_mono (locus_mono le_rfl le U U' (std_zero ∅).valid (U.at_of_std (std_zero ∅)))).trans k₀.ge
  have off : V \ T.primes = V := sdiff_eq_left.2 <| Set.disjoint_left.2 fun v m t =>
    (lev'.mem _ (T.mem_primes.1 t)).elim (tame (sub m).2) fun a => A.moving _ a (fixed_le (sub m).1)
  replace few := MultiplicityBoundedOn.level (V := V) 𝔣 𝔫 c₀ (𝔭 := ⊥) (by rwa [off]) 𝔣' le dp dp' (si.rel.trans k₀.ge) (si'.rel.trans lJ)
  obtain ⟨ψ, rfl⟩ := fac su (kc.trans_le lJ)
  obtain ⟨φ, rfl⟩ := fac su (kc.trans_le kg.ge)
  have := RingHom.ker_isPrime ψ
  obtain ⟨hp, sm⟩ := small 𝔣' c
  have := LValueAlgebra.fin 𝔣' 𝔫 dp' (φ.comp c) d
  refine Submodule.eq_of_le_of_finrank_eq (le_iInf fun a => iInf_le_of_le (⟨a.1, trivial, a.1.2.2⟩, a.2) le_rfl) ?_
  rw [(si'.tight kg).2 .univ (Set.subset_univ _), finrank_pt _ _ _ dp', show RingHom.ker φ = ⊥ from Ideal.comap_injective_of_surjective c su (kg.trans kc.symm)]
  refine ((si'.mult _ c l kc).1.mult_eq 𝔫 dp' hp sm (.inl rfl) fun s => (Finset.sum_le_sum fun d _ => ?_).trans (few s)).symm
  rw [LValueAlgebra.mult_map dp' c su ψ (.inl rfl)]
  exact 𝔫.mult_mono dp' hp sm (.inl rfl) bot_le subset_rfl

variable {𝔣 𝔫} {f g : 𝕋 (OO W) D.K n →+* k} {j : ℤ}

theorem occurs_int (dp : S.IsDeep) (h : 𝔣.Occurs (𝔣.ord 𝔫) g j) {v : TamePrime D.K} (no : v.1 ∉ S.primes) (i) : (g.comp 𝔣.ι).IsIntegralElem (g ((uT _ _ n).rev v i)) := by
  have := Fr.completeNoetherianLocal_powerSeries W (Fin 𝔣.r)
  have : IsNoetherianRing (OO 𝔣.Λ) := by cases Fr.isCNL_ultrapower 𝔣.Λ; assumption
  have := (Fr.isCNL_ultrapower 𝔣.Λ).isLocalRing
  have := Fr.isCNL_ultrapower 𝔣.Λ
  obtain ⟨x, ne, eg⟩ := h
  obtain ⟨r, h, e⟩ := fibre 𝔣 𝔫 (Sh.lim _) (g.comp 𝔣.ι) (g := g) rfl
  exact fibre_int h (betti 𝔣 𝔫 dp (ae 𝔣)) (above 𝔣 𝔫 dp _) ne (e (𝔫.hecke _ S _ v.1 i)) (eg v no i)

theorem occurs_eq (h : 𝔣.Occurs (𝔣.ord 𝔫) g j) (e : g.comp 𝔣.ι = f.comp 𝔣.ι) (few : pt 𝔣 𝔫 f .univ j = pt 𝔣 𝔫 f V j)
    (eq : ∀ v : TamePrime D.K, v.1 ∈ V \ S.primes → ∀ i, g ((uT _ _ n).rev v i) = f ((uT _ _ n).rev v i)) {v : TamePrime D.K} (no : v.1 ∉ S.primes) (i) :
    g ((uT _ _ n).rev v i) = f ((uT _ _ n).rev v i) := by
  have tr (Φ : ∀ Y : ArtinAllFields.OperatorCalculus.Cx k, (𝔣.Ops 𝔫 → CategoryTheory.End Y) → Prop) := (same 𝔣 𝔫 g Φ).symm.trans <|
    (congrArg (fun x => Φ _ (𝔫.sop ⊥ x 𝔣.y.st)) (show g.comp 𝔣.x = f.comp 𝔣.x from congrArg (·.comp (Sh.lim 𝔣.Λ)) e)).trans (same 𝔣 𝔫 f Φ)
  obtain ⟨x, ne, eg⟩ := (tr fun Y op => ∃ h : Y.homology j, h ≠ 0 ∧ ∀ v : TamePrime D.K, v.1 ∉ S.primes → ∀ i,
    (HomologicalComplex.homologyMap (op (𝔫.hecke _ S _ v.1 i)) j).hom h = g ((uT _ D.K n).rev v i) • h).mp h
  have iff (V) : x ∈ pt 𝔣 𝔫 f V j ↔ ∀ a : (V \ S.primes : Set _) × ℕ, g (tv a) = f (tv a) := mem_genEig ne fun a => eg ⟨a.1, tame a.1.2.2⟩ a.1.2.2 a.2
  exact (iff _).1 (few.ge ((iff V).2 fun a => eq _ a.1.2 _)) (⟨v, trivial, no⟩, i)

theorem val_th (𝔞 : LevelAlphabet 𝔱 S) {s : 𝒰 (OO W) D.K n →+* k} (le : Cond.locus {} 𝔶 S ≤ RingHom.ker s) {l a b} (h : (𝔱.fr n S).Th (hecke (Cond.locus {} 𝔶 S)) (𝔞.op n l) a b)
    (ne : s (data _ _ n b) ≠ 0) : s (data _ _ n b) * 𝔞.val 𝔶 s l = s (data _ _ n a) := by
  obtain ⟨x, y, u, th, (e : _ * 𝔞.val 𝔶 s l = _)⟩ := Classical.epsilon_spec (p := fun x => ∃ a b, IsUnit (s b) ∧ (𝔱.fr n S).ThU (Cond.locus {} 𝔶 S) (𝔞.op n l) a b ∧ s b * x = s a)
    ⟨_, data _ _ n a, _, ne.isUnit, fun a' b' h' => by
      rw [← map_mul, ← map_mul, ← map_sub, ← Ideal.mem_comap, ← ThetaCoefficients.gen_eq_zero, RingHom.map_sub, RingHom.map_mul, RingHom.map_mul, ← h, ← h']; ring, mul_div_cancel₀ _ ne⟩
  have := (RingHom.sub_mem_ker_iff s).1 (le (th a b h))
  rw [s.map_mul, s.map_mul, ← e] at this
  exact u.mul_left_cancel (by linear_combination this)

theorem central {U : 𝔣.Ops 𝔫} (h : 𝔣.IsLetter U) : Central 𝔫 U := fun w i => by
  obtain ⟨v, e, -⟩ := 𝔫.existsUnique_prime fun _ => w
  filter_upwards [h.comm v i, show ∀ᶠ i : StageIndex₂ in Pat.StageUltrafilter₃, 𝔫.pl v i.2 = w from eventually_bind.2 (.of_forall fun _ => eventually_map.2 e)] with j h e
  rw [← e]; exact h

theorem exists_gen {R : Type} [CommRing R] {g : R →+* k} {J} (e : RingHom.ker g = J) : ∃ ψ : _ →+* k, ψ.comp (RankInduction₂.gen J) = g := by
  subst e
  have := RingHom.ker_isPrime g
  exact ⟨IsFractionRing.lift g.kerLift_injective, RingHom.ext fun _ => IsFractionRing.lift_algebraMap g.kerLift_injective _⟩

theorem only_val (𝔞 : LevelAlphabet 𝔱 S) (si : MC.Simple (𝔱.fr n S) 𝔱.𝔫 (hecke (Cond.locus {} 𝔶 S))) {s : 𝒰 (OO W) D.K n →+* k} (ke : RingHom.ker s = Cond.locus {} 𝔶 S) :
    𝔞.Only (s.comp (data _ _ n).toRingHom) (𝔞.val 𝔶 s) := fun M φ e h l => by
  have km : RingHom.ker M.g = hecke (Cond.locus {} 𝔶 S) := by rw [e, RingHom.ker_comp_of_injective _ φ.injective, ← ke]; rfl
  obtain ⟨ψ, eψ⟩ := exists_gen km
  obtain ⟨_, -, o⟩ := si.isLine.line
  have := si.prime
  have sc := si.sc km (by rw [← eψ]; exact o.has.map ψ) (central (𝔞.letter n l)) (val := ψ ∘ (𝔱.fr n S).theta _)
  obtain ⟨a, b, no, th⟩ := ThetaCoefficients.exists_frac ((𝔱.fr n S).theta (hecke (Cond.locus {} 𝔶 S)) (𝔞.op n l))
  have ne : s (data _ _ n b) ≠ 0 := fun z => no (ke.le z)
  have q (r) : ψ (RankInduction₂.gen _ r) = φ (s (data _ _ n r)) := RingHom.congr_fun (eψ.trans e) r
  have v := congrArg ψ th
  rw [ψ.map_mul, q, q, ← val_th 𝔞 ke.ge th ne, φ.map_mul, mul_right_inj' ((map_ne_zero φ).2 ne)] at v
  rw [← v]
  exact sub_scalar h.2 (LValueAlgebra.fin _ _ si.deep _) (fun a b => (LValueAlgebra.comm (V := .univ) (V' := .univ) (𝔱.fr n S) 𝔱.𝔫 a b).map (LValueAlgebra.ρ _ _ M.g)) (fun a => M.g (tv a))
    (fun a => ⟨.inr (⟨⟨a.1, tame a.1.2.2⟩, a.1.2.2⟩, a.2), rfl, rfl⟩) (.inl l) sc

end ArtinAllFields.EF.RankInduction₂.Purity₃.ProductFormula₂
