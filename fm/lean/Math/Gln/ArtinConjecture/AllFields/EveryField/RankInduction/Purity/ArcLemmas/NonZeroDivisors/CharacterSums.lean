import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ArcLemmas.NonZeroDivisors.IndependentTranslates
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Product
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.CancellationLemmas.ProductRules
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ThetaPoles
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ThetaValues
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Small
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.HeckeEigenline
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.ArcLemmas.MeasureNonZeroDivisors
open IsLocalRing Gal Filter Function
open Pat (OO)
open ArtinSoluble.CA (IsCNL)
variable {p : ℕ} [Fact p.Prime] {W R K : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [CommRing R] [Field K] {D : Setting p} {A : D.Cls} {n b : ℕ} {S T : D.K.Lev} {𝔱 : ComplexChoices W D}

theorem exists_ring [IsLocalRing R] {I J : Ideal R} (_ : IsCNL (R ⧸ I)) (le : I ≤ J) [J.IsPrime] (m : (p : R) ∈ maximalIdeal R) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsCNL B) (_ : IsDomain B) (_ : ArtinSoluble.PComplete p B) (_ : Algebra B (FractionRing (R ⧸ J))) (_ : IsFractionRing B (FractionRing (R ⧸ J)))
      (π : R →+* B), IsLocalHom π ∧ RingHom.ker π = J ∧ (algebraMap B _).comp π = gen J :=
  have c := ArtinSoluble.CA.isCNL_of_surjective_of_nontrivial _ (Ideal.Quotient.factor_surjective le)
  have l := (Ideal.Quotient.mk_surjective (I := J)).isLocalHom
  ⟨R ⧸ J, _, c, inferInstance, .of_mem _ (map_nonunit (Ideal.Quotient.mk J) _ m), inferInstance, inferInstance, _, l, Ideal.mk_ker, rfl⟩

theorem gen_lift {g : R →+* K} {J} (e : RingHom.ker g = J) : ∃ ψ : _ →+* K, ψ.comp (gen J) = g := by
  subst e
  have := RingHom.ker_isPrime g
  exact ⟨IsFractionRing.lift (K := FractionRing (R ⧸ RingHom.ker g)) g.kerLift_injective, RingHom.ext fun x => IsFractionRing.lift_algebraMap g.kerLift_injective (Ideal.Quotient.mk _ x)⟩

section
variable {O : Type} [CommRing O] [IsScal p O] {𝔶 𝔯 : Ideal (𝒰 O D.K n)}

theorem at_zero (U : IsUnobstructed₃ 𝔶 S) (Z) : Cond.At { zero := Z } 𝔶 := U.at_of_std (b := n + 1) ⟨fun _ _ _ => (if_neg fun h => by omega).symm, nofun⟩

theorem locus_le (U : IsUnobstructed₃ 𝔶 S) {w w' Z} (a : Cond.At { wt := w, zero := Z } 𝔶) (a' : Cond.At { wt := w', zero := .univ } 𝔶) (l : ∀ v i h, w v i = some h → w' v i = some h) :
    Cond.locus { wt := w, zero := Z } 𝔶 S ≤ Cond.locus { wt := w', zero := .univ } 𝔶 S := by
  refine locus_mono (Ideal.span_mono fun r e => ?_) le_rfl U U a.1 a'
  cases e with
  | w => exact .w
  | tri v g i k h => exact .tri v g i k h
  | chr v g i => exact .chr v g i
  | tors v g j h => exact .tors v g j h
  | wt v g i h e m => exact .wt v g i h (l _ _ _ e) m
  | zero j h => exact .zero j trivial
  | cut v g i k h => exact .cut v g i k h
  | half v g i k h => exact h.elim
  | tie v g i k h => exact h.elim
  | modp a h => exact h.elim

variable (𝔶 𝔯 S) in
structure Split : Prop extends Nice (Cond.locus { zero := .univ } 𝔶 S) 𝔯 𝔶 where
  char : (p : 𝒰 O D.K n) ∉ 𝔯

theorem Split.nice (h : Split S 𝔶 𝔯) (U : IsUnobstructed₃ 𝔶 S) (Z) : Nice (Cond.locus { zero := Z } 𝔶 S) 𝔯 𝔶 :=
  ⟨h.prime, (locus_le U (at_zero U _) (at_zero U _) fun _ _ _ => id).trans h.ge, h.le, h.avoids⟩

theorem exists_split (U : IsUnobstructed₃ 𝔶 S) (b) : ∃ 𝔯, Split S 𝔶 𝔯 ∧ (blk D b).locus 𝔶 S ≤ 𝔯 :=
  have a := U.at_of_std (std_zero_condition (b := b) .univ)
  have N := U.nice a
  ⟨_, ⟨⟨N.prime, locus_le U (w' := (blk D b).wt) (at_zero U _) a nofun, N.le, N.avoids⟩, (U.p_mem a).1⟩,
    locus_le U (w := (blk D b).wt) (w' := (blk D b).wt) (U.at_of_std std_blk) a fun _ _ _ => id⟩

theorem sheet_le (U : IsUnobstructed₃ 𝔶 S) (b) : Cond.locus {} 𝔶 S ≤ (blk D b).locus 𝔶 S := by
  refine locus_mono (Ideal.span_mono fun r e => ?_) le_rfl U U (at_zero U ∅).1 (U.at_of_std std_blk)
  cases e with
  | w => exact .w
  | tri v g i k h => exact .tri v g i k h
  | chr v g i => exact .chr v g i
  | tors v g j h => exact .tors v g j h
  | cut v g i k h => exact .cut v g i k h
  | _ => contradiction

theorem split_summand (y : IsBase A 𝔶) {c k} (l : c + k ≤ n) : ∀ᶠ S in high A, ∀ 𝔯, Split S 𝔶 𝔯 → Split S (summand 𝔶 c k) (summand 𝔯 c k) := by
  filter_upwards [high_le (y.summand_locus l), high_le y.eventually_isUnobstructed] with S e U 𝔯 h
  exact ⟨⟨h.prime.comap _, (e _ (at_zero U .univ) rfl fun _ _ _ => trivial).ge.trans (Ideal.comap_mono h.ge), Ideal.comap_mono h.le, fun v i j ne => by
    simpa only [Ideal.mem_comap, map_sub, map_mul, FlaggedLoci.map_epow, ClearPoints.sub_δ l] using h.avoids v ((Summands₂.sh_inj l).ne ne)⟩, by simpa using h.char⟩

theorem p_mem {σ : Type} : (p : Ser O σ) ∈ maximalIdeal _ := fun u => IsScal.p_mem (by simpa using u.map (Ser.const O))
end

variable {𝔶 𝔯 𝔮 : Ideal (𝒰 (OO W) D.K n)}

variable (𝔱) in
theorem high_ready (y : MC.SimpleBase A 𝔶) : ∀ᶠ S in high A, Ready 𝔱 A 𝔶 S := by
  filter_upwards [y.2, high_le y.1.eventually_isUnobstructed, high_le far_isLevel, mem_inf_of_right (mem_principal_self _), y.1.unram] with S s U l L un
  exact ⟨y.1, l.1, L, U, (s _ _).isLine, un⟩

theorem bases (y : ∀ c k, c + k ≤ n → MC.SimpleBase A (summand 𝔶 c k)) : MC.SimpleBase A 𝔶 ∧
    ∀ {c k}, c + k ≤ n → ∀ c' k', c' + k' ≤ k → MC.SimpleBase A (summand (summand 𝔶 c k) c' k') := by
  have h := y 0 n (by omega)
  rw [summand_self] at h
  obtain ⟨S, co⟩ := h.1.level
  refine ⟨h, fun l c' k' l' => ?_⟩
  rw [summand_summand l l' fun j _ => co (FlaggedLoci.mem_core (.zero j trivial))]
  exact y _ _ (by omega)

theorem val_one [Algebra (ArtinSoluble.L.Op.Witt p) W] {𝔶 : Ideal (𝒰 (OO W) D.K 0)} (r : Ready 𝔱 A 𝔶 S) {g : 𝕋 (OO W) D.K 0 →+* R} (le : hecke (Cond.locus {} 𝔶 S) ≤ RingHom.ker g) :
    ∃ val, (𝔱.fr 0 S).Has ((𝔱.fr 0 S).ord 𝔱.𝔫) g val ∧ ∀ X, ∃ a, (𝔱.fr 0 S).Th (hecke (Cond.locus {} 𝔶 S)) X a 1 ∧ val X = g a := by
  have ge : hecke (Cond.all (OO W) 0 {} S) ≤ hecke (Cond.locus {} 𝔶 S) := Ideal.comap_mono (TowerConstituents.nice r).ge
  have li := r.line
  generalize hecke (Cond.locus {} 𝔶 S) = J at *
  obtain ⟨B, _, q, φ, ψ, su, k, rfl, e⟩ : ∃ (B : Type) (_ : CommRing B) (q : _ →+* B) (φ : B →+* R) (ψ : B →+* _), Surjective q ∧ RingHom.ker q = J ∧ φ.comp q = g ∧ ψ.comp q = gen J :=
    ⟨_, _, Ideal.Quotient.mk J, Ideal.Quotient.lift J g le, _, Ideal.Quotient.mk_surjective, Ideal.mk_ker, rfl, rfl⟩
  obtain ⟨val, h, -⟩ := has_one 𝔱 (TowerConstituents.deep r) r.large (ge.trans k.ge)
  obtain ⟨_, sup, o⟩ := li.line
  have h' := h.map ψ
  rw [e] at h'
  refine ⟨_, h.map φ, fun X => (su (val X)).imp fun a ha => ⟨?_, congrArg φ ha.symm⟩⟩
  rw [Frame.Th, ← ThetaCoefficients.unique o sup h', RingHom.map_one, one_mul, ← e]
  exact congrArg ψ ha.symm

variable [Algebra (ArtinSoluble.L.Op.Witt p) W] {𝔷 : ZetaOperatorFamily 𝔱} {κ : 𝔷.Kind} {N : Subgroup T.LevelClassGroup}

theorem admissible_of_isDeep (dp : S.IsDeep) (le : 𝔷.X κ ⊔ S ≤ T) (U g k) : 𝔷.Ok false S (κ, ⟨T, U, g, k⟩) := ⟨le, nofun, fun _ => ZetaOperatorFamily.isLetter dp le⟩

variable (ok : ∀ U g k, 𝔷.Ok false S (κ, ⟨T, U, g, k⟩))

variable (N 𝔶) in
def IndAt (s : 𝒰 (OO W) D.K n →+* R) : Prop := Ind N fun U g k => (𝔷.zetaAlphabet false S).val 𝔶 s ⟨_, ok U g k⟩

variable {ok}
theorem IndAt.mono (h : IndAt 𝔶 N ok (gen 𝔯)) (r : Ready 𝔱 A 𝔶 S) (ni : Nice (Cond.locus {} 𝔶 S) 𝔯 𝔶) {s : _ →+* K} (ge : Cond.locus {} 𝔶 S ≤ RingHom.ker s)
    (le : RingHom.ker s ≤ 𝔯) : IndAt 𝔶 N ok s := by
  have := ni.prime
  refine Ind.gen h (le.trans (TowerConstituents.ker_gen 𝔯).ge) fun U g k => ?_
  obtain ⟨a, c, ne, t⟩ := (TowerConstituents.rat (𝔞 := 𝔷.zetaAlphabet false S) r ni ⟨_, ok U g k⟩).2
  exact ⟨a, c, mt ThetaCoefficients.gen_eq_zero.1 ne, (TowerConstituents.fine ni ge le).spec r t, (TowerConstituents.fine ni (ni.ge.trans (TowerConstituents.ker_gen 𝔯).ge) (TowerConstituents.ker_gen 𝔯).le).spec r t⟩

theorem IndAt.hecke (h : IndAt 𝔶 N ok (gen 𝔮)) (r : Ready 𝔱 A 𝔶 S) (ni : Nice (Cond.locus {} 𝔶 S) 𝔮 𝔶) {s : _ →+* K} (le : RingHom.ker s ≤ RankInduction₂.hecke 𝔮) {v : _ → _ → _ → K}
    (e : ∀ U g k, ∃ a, ∃ c ∉ RankInduction₂.hecke 𝔮, (𝔱.fr n S).Th (RankInduction₂.hecke (Cond.locus {} 𝔶 S)) (𝔷.op n S (κ, ⟨T, U, g, k⟩)) a c ∧ s c * v U g k = s a) : Ind N v := by
  have := ni.prime
  refine Ind.gen h (s := s) (s' := (gen 𝔮).comp (data (OO W) D.K n).toRingHom) (by rwa [← RingHom.comap_ker, TowerConstituents.ker_gen]) fun U g k => ?_
  obtain ⟨a, c, ne, t, e⟩ := e U g k
  exact ⟨a, c, mt ThetaCoefficients.gen_eq_zero.1 ne, e, (TowerConstituents.fine ni (ni.ge.trans (TowerConstituents.ker_gen 𝔮).ge) (TowerConstituents.ker_gen 𝔮).le).spec (𝔞 := 𝔷.zetaAlphabet false S) r (TowerConstituents.thU t)⟩

theorem ind_one {𝔶 𝔯 : Ideal (𝒰 (OO W) D.K 0)} (r : Ready 𝔱 A 𝔶 S) (h : Split S 𝔶 𝔯) (reg : 𝔷.Reg S κ T N) : IndAt 𝔶 N ok (gen 𝔯) := by
  have := h.prime
  have ni := h.nice r.unob ∅
  obtain ⟨B, _, _, _, _, _, _, π, _, k, e⟩ := exists_ring (r.unob.isCompleteNoetherianLocal_locus (at_zero r.unob _)) h.ge p_mem
  have ne : (p : B) ≠ 0 := fun z => h.char (k.le ((map_natCast π p).trans z))
  have : IsLocalHom (data (OO W) D.K 0).toRingHom := ⟨(Ser.isLocalHom_ser (data (OO W) D.K 0)).1⟩
  have le : hecke (Cond.locus {} 𝔶 S) ≤ RingHom.ker (π.comp (data (OO W) D.K 0).toRingHom) := fun _ m => k.ge (ni.ge m)
  obtain ⟨val, has, th⟩ := val_one r le
  obtain ⟨μ, hμ⟩ := ZetaOperatorFamily.meas_has (𝔷 := 𝔷) (κ := κ) (T := T) (TowerConstituents.deep r) (ok ⊤ 1 0).le (mem_nonZeroDivisors_of_ne_zero ne) has
  refine (ind_congr (IsFractionRing.injective B _) one_ne_zero fun U g j => ?_).1
    (ind_of_noDiv (CancellationLemmas₂.noDiv rfl reg ((Ideal.comap_mono (TowerConstituents.nice r).ge).trans le) has hμ ⊥ ne))
  obtain ⟨a, t, v⟩ := th ((𝔷.zetaAlphabet false S).op 0 ⟨_, ok U g j⟩)
  have := (TowerConstituents.fine ni (ni.ge.trans (TowerConstituents.ker_gen 𝔯).ge) (TowerConstituents.ker_gen 𝔯).le).spec r (TowerConstituents.thU t)
  rw [map_one, RingHom.map_one] at this
  rw [this, (hμ U g j).trans v]
  exact RingHom.congr_fun e _

theorem ind_step {C : Cut n} {u : 𝔷.Units n S} (un : ZetaOperatorFamily.IsUnits u C 𝔶 b) (U : IsUnobstructed₃ 𝔶 S) (h : Split S 𝔶 𝔯) (hN : N ∈ [⊥, CommGroup.torsion T.LevelClassGroup])
    (h₁ : IndAt (summand 𝔶 C.c C.k) N ok ((gen 𝔯).comp (C.constituentSubMap (OO W) D.K).toRingHom))
    (h₂ : IndAt (summand 𝔶 C.c' C.k') N ok ((gen 𝔯).comp (C.other (OO W) D.K).toRingHom)) : IndAt 𝔶 N ok (gen 𝔯) := by
  have := h.prime
  obtain ⟨B, _, _, _, _, _, _, π, _, -, e⟩ := exists_ring (U.isCompleteNoetherianLocal_locus (at_zero U _)) h.ge p_mem
  have := TowerConstituents.charZero_gen h.char
  have := (algebraMap B (FractionRing (_ ⧸ 𝔯))).charZero
  have : IsLocalHom (C.data₃ (OO W) D.K).toRingHom := ⟨(Ser.isLocalHom_ser (C.data₃ (OO W) D.K)).1⟩
  have t := un.prod false 𝔯 (h.nice U _)
  rw [show (gen 𝔯).comp (C.data₃ (OO W) D.K).toRingHom = (algebraMap B _).comp (π.comp (C.data₃ (OO W) D.K).toRingHom) by rw [← e, RingHom.comp_assoc]] at t
  obtain ⟨m, x, x', μ, μ', e₁, e₂, e₃⟩ := CancellationLemmas₂.timesAt (IsFractionRing.injective B _) t κ T
  exact Ind.mul (p := p) hN h₁ h₂ (CancellationLemmas₂.isUnit_unit _) (fun U g k => e₁ U g k _) (fun U g k => e₂ U g k _) fun U g k => e₃ U g k _

variable (𝔷) in
theorem ind_split (y : ∀ c k, c + k ≤ n → MC.SimpleBase A (summand 𝔶 c k)) : ∀ᶠ S in high A, ∀ κ (T : D.K.Lev) (ok : ∀ U g k, 𝔷.Ok false S (κ, ⟨T, U, g, k⟩)),
    ∀ N ∈ [⊥, CommGroup.torsion T.LevelClassGroup], 𝔷.Reg S κ T N → ∀ 𝔯, Split S 𝔶 𝔯 → IndAt 𝔶 N ok (gen 𝔯) := by
  induction n using Nat.strong_induction_on with | _ n ih
  obtain ⟨y', ys⟩ := bases y
  obtain rfl | pos := n.eq_zero_or_pos
  · filter_upwards [high_ready 𝔱 y'] with S r κ T ok N _ reg 𝔯 h using ind_one r h reg
  have C : Cut n := ⟨n - 1, 0, true, by omega⟩
  obtain ⟨l₁, l₂, -⟩ := cut_le C
  have := C.sum
  filter_upwards [high_ready 𝔱 y', high_ready 𝔱 (y _ _ l₁), high_ready 𝔱 (y _ _ l₂), ih _ (by omega) (ys l₁), ih _ (by omega) (ys l₂), split_summand y'.1 l₁,
    split_summand y'.1 l₂, ZetaOperatorFamily.exists_units C 𝔷 y y' 0] with S r r₁ r₂ i₁ i₂ s₁ s₂ ⟨u, un⟩ κ T ok N hN reg 𝔯 h
  have := h.prime
  have k₁ : RingHom.ker ((gen 𝔯).comp (C.constituentSubMap (OO W) D.K).toRingHom) = summand 𝔯 C.c C.k := Ideal.ext fun _ => ThetaCoefficients.gen_eq_zero (J := 𝔯)
  have k₂ : RingHom.ker ((gen 𝔯).comp (C.other (OO W) D.K).toRingHom) = summand 𝔯 C.c' C.k' := Ideal.ext fun x => (ThetaCoefficients.gen_eq_zero (J := 𝔯)).trans <| by
    have := 𝔯.mem_of_dvd (C.other_sub x) ((h.nice r.unob ∅).ge ((TowerConstituents.nice r).ge (Ideal.mem_sup_right (Ideal.subset_span .w))))
    exact ⟨fun m => (Submodule.sub_mem_iff_right 𝔯 m).1 this, fun m => (Submodule.sub_mem_iff_left 𝔯 m).1 this⟩
  have n₁ := (s₁ 𝔯 h).nice r₁.unob ∅
  have n₂ := (s₂ 𝔯 h).nice r₂.unob ∅
  exact ind_step un r.unob h hN ((i₁ κ T ok N hN reg _ (s₁ 𝔯 h)).mono r₁ n₁ (n₁.ge.trans k₁.ge) k₁.le) ((i₂ κ T ok N hN reg _ (s₂ 𝔯 h)).mono r₂ n₂ (n₂.ge.trans k₂.ge) k₂.le)

theorem noDiv_at [IsCNL R] [IsDomain R] {g : 𝕋 (OO W) D.K n →+* R} (_ : IsLocalHom g) (ker : RingHom.ker g = hecke 𝔮) (ch : (p : 𝒰 (OO W) D.K n) ∉ 𝔮)
    (hN : N ∈ [⊥, CommGroup.torsion T.LevelClassGroup]) {μ : MC.𝔸 R T.LevelClassGroup} (h : Ind N (MC.co μ)) : CancellationLemmas₂.NoDiv N ⊥ μ :=
  have : ArtinSoluble.PComplete p R := .of_mem (maximalIdeal R) (map_natCast g p ▸ map_nonunit g _ p_mem)
  have := TowerConstituents.charZero (padicIntHom p R) fun z => ch (by simpa using ker.le ((map_natCast g p).trans z))
  h.noDiv (p := p) hN

theorem IndAt.sheet (h : IndAt 𝔶 N ok (gen 𝔯)) (r : Ready 𝔱 A 𝔶 S) (sp : Split S 𝔶 𝔯) {g : _ →+* K} (ker : RingHom.ker g = RankInduction₂.hecke (Cond.locus {} 𝔶 S)) {val}
    (has : (𝔱.fr n S).Has ((𝔱.fr n S).ord 𝔱.𝔫) g val) : Ind N fun U a k => val (𝔷.op n S (κ, ⟨T, U, a, k⟩)) := by
  have ni := TowerConstituents.nice r
  have := ni.prime
  refine (h.mono r (sp.nice r.unob ∅) (TowerConstituents.ker_gen _).ge ((TowerConstituents.ker_gen _).trans_le (sp.nice r.unob ∅).ge)).hecke r ⟨ni.prime, le_rfl, ni.le, ni.avoids⟩ ker.le fun U a k => ?_
  obtain ⟨ψ, rfl⟩ := gen_lift ker
  obtain ⟨x, c, ne, e⟩ := ThetaCoefficients.exists_frac ((𝔱.fr n S).theta (RankInduction₂.hecke (Cond.locus {} 𝔶 S)) (𝔷.op n S (κ, ⟨T, U, a, k⟩)))
  refine ⟨x, c, ne, e, ?_⟩
  rw [r.line.unique ψ has]
  exact (ψ.map_mul _ _).symm.trans (congrArg ψ e)

theorem IndAt.on_blk (U : Ready 𝔱 A 𝔶 S) (h : ∀ 𝔯, Split S 𝔶 𝔯 → IndAt 𝔶 N ok (gen 𝔯)) (b) : IndAt 𝔶 N ok (gen ((blk D b).locus 𝔶 S)) := by
  obtain ⟨𝔯, sp, le⟩ := exists_split U.unob b
  have := (U.unob.nice (U.unob.at_of_std (std_blk (b := b)))).prime
  exact (h 𝔯 sp).mono U (sp.nice U.unob ∅) ((sheet_le U.unob b).trans (TowerConstituents.ker_gen _).ge) ((TowerConstituents.ker_gen _).trans_le le)

theorem denom {Ω : Type*} {J 𝔮 : Ideal R} (q : 𝔮.IsPrime) {θ : Ω → FractionRing (R ⧸ J)} {Z : Set Ω} (fg : (Submodule.span R (θ '' Z)).FG) {o} (one : θ o = 1)
    (h : ∀ X ∈ Z, ∃ a, ∃ c ∉ 𝔮, gen J c * θ X = gen J a) : ∃ a : Ω → R, a o ∉ 𝔮 ∧ ∀ X ∈ Z, gen J (a o) * θ X = gen J (a X) := by
  classical
  obtain ⟨s, sub, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 fg
  have : ∀ x ∈ s, ∃ a, ∃ c ∉ 𝔮, gen J c * x = gen J a := fun x m => (sub m).elim fun X m => m.2 ▸ h X m.1
  choose! a c ne eq using this
  have le : Submodule.span R (θ '' Z) ≤ (LinearMap.range (Algebra.linearMap R _)).comap (LinearMap.mulLeft R (gen J (s.prod c))) := e.trans_le <| Submodule.span_le.2 fun x m => by
    obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem c m
    exact ⟨a x * d, show gen J (a x * d) = gen J (∏ i ∈ s, c i) * x by rw [hd, RingHom.map_mul, RingHom.map_mul, ← eq x m]; ring⟩
  have : ∀ X ∈ Z, ∃ a, gen J a = gen J (s.prod c) * θ X := fun X m => le (Submodule.subset_span ⟨X, m, rfl⟩)
  choose! f hf using this
  refine ⟨update f o (s.prod c), by rw [update_self]; exact 𝔮.primeCompl.prod_mem ne, fun X m => ?_⟩
  obtain rfl | n := eq_or_ne X o
  · rw [one, mul_one]
  · rw [update_self, update_of_ne n, hf X m]

theorem exists_denom (r : Ready 𝔱 A 𝔶 S) (inn : RankInduction₂.Inner (Cond.locus {} 𝔶 S) 𝔮 𝔶) : ∃ a : (𝔱.fr n S).Ops 𝔱.𝔫 → _, a 1 ∉ hecke 𝔮 ∧
    ∀ X, (𝔱.fr n S).IsLetter X → (𝔱.fr n S).Th (hecke (Cond.locus {} 𝔶 S)) X (a X) (a 1) := by
  have := TowerConstituents.noeth r
  obtain ⟨_, -, o⟩ := r.line.line
  exact denom (inn.prime.comap _) (r.line.fg_span (TowerConstituents.deep r) {X | (𝔱.fr n S).IsLetter X}) (ThetaCoefficients.val_one o.has) fun X m =>
    r.line.defAt (Z := {X | (𝔱.fr n S).IsLetter X}) (TowerConstituents.deep r) (TowerConstituents.nice r).prime (TowerConstituents.nice r).ge (fun _ => id) (inn.smooth r.base r.level r.unob (at_zero r.unob ∅) rfl).1
      (Subring.subset_closure (.inl m))

end ArtinAllFields.EF.RankInduction₂.Purity₃.ArcLemmas.MeasureNonZeroDivisors
