import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.CancellationLemmas.ResidueCancellation
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ArcLemmas.ThetaNonZeroDivisor
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ArcLemmas.NonZeroDivisors.IndependentTranslates
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ThetaValues
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃
open IsLocalRing Gal Function ArtinSoluble.CA
open MC (𝔸 co measureRingMap glob)
open Pat (OO)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {n b : ℕ} {S T : D.K.Lev} {𝔱 : ComplexChoices W D}
  {C : Cut n} [Algebra (ArtinSoluble.L.Op.Witt p) W] {𝔷 : ZetaOperatorFamily 𝔱} {u : 𝔷.Units n S} {r : Bool} {κ : 𝔷.Kind}
  {k B B' ι ι' : Type} [Field k] [CommRing B] [IsCNL B] [CommRing B'] [IsCNL B'] [Fintype ι] [Fintype ι']
  {A : D.Cls} {𝔶 : Ideal (𝒰 (OO W) D.K n)}
namespace CancellationLemmas₂

theorem noDiv_map [IsDomain B] [CharZero B] (hp : (p : B) ∈ maximalIdeal B) {N} (hN : N ∈ [⊥, CommGroup.torsion T.LevelClassGroup]) {μ : 𝔸 B T.LevelClassGroup} (h : NoDiv N ⊥ μ) (π : B →+* B') [IsLocalHom π] (𝔭 : Ideal B') [𝔭.IsPrime]
    (e : ∀ b, π b ∈ 𝔭 → b = 0) : NoDiv N 𝔭 (measureRingMap π μ) := by
  obtain ⟨A, _, _, s, _, ψ, -, inj, eq⟩ := exists_image (Ideal.Quotient.mk 𝔭)
  have k (x) : x ∈ 𝔭 ↔ s x = 0 := by rw [← Ideal.Quotient.eq_zero_iff_mem, ← eq]; exact map_eq_zero_iff ψ inj
  have z (x) (h : s.comp π x = 0) : x = 0 := e x ((k _).2 h)
  have := inj.isDomain
  have : CharZero A := (RingHom.charZero_iff ((injective_iff_map_eq_zero _).2 z)).1 ‹_›
  have : ArtinSoluble.PComplete p A := .of_mem (maximalIdeal _) (map_natCast (s.comp π) p ▸ map_nonunit (s.comp π) _ hp)
  have i : ArcLemmas.MeasureNonZeroDivisors.Ind N (co (measureRingMap s (measureRingMap π μ))) := (ArcLemmas.MeasureNonZeroDivisors.ind_of_noDiv h).transfer (s.comp π) (.id B) z fun U g k => ⟨co μ U g k, by rw [coeff_measureMap, coeff_measureMap, RingHom.comp_apply], rfl⟩
  intro ν
  simpa only [← (measureRingMap s).map_mul, coeff_measureMap, Ideal.mem_bot, k] using i.noDiv (p := p) hN (measureRingMap s ν)

theorem exists_gen {R : Type} [CommRing R] {g : R →+* k} {J} (e : RingHom.ker g = J) : ∃ ψ : _ →+* k, ψ.comp (gen J) = g := by
  subst e
  have := RingHom.ker_isPrime g
  exact ⟨IsFractionRing.lift g.kerLift_injective, RingHom.ext fun r => IsFractionRing.lift_algebraMap g.kerLift_injective _⟩

theorem nice_of (U : IsUnobstructed₃ 𝔶 S) {w w' Z Z' b'} (s : ({ wt := w, zero := Z } : Cond D.K).Std n b) (s' : ({ wt := w', zero := Z' } : Cond D.K).Std n b')
    (lt : n < b) (z : Z ⊆ Z') : Nice (Cond.locus { wt := w, zero := Z } 𝔶 S) (Cond.locus { wt := w', zero := Z' } 𝔶 S) 𝔶 := by
  refine { U.nice (U.at_of_std s') with ge := locus_mono (Ideal.span_mono fun _ (h : Cond.Eqn _ _ _ _) => ?_) le_rfl U U s.valid (U.at_of_std s') }
  induction h with
  | w => exact .w
  | tri v g i k h => exact .tri v g i k h
  | chr v g i => exact .chr v g i
  | tors v g j h => exact .tors v g j h
  | wt v g i h a _ => have := (FlaggedLoci.blk_wt.1 ((s.wt v i i.is_le).symm.trans a)).1.2.1; omega
  | zero j h => exact .zero j (z h)
  | cut v g i k h => exact .cut v g i k h
  | half v g i k a b => exact .half v g i k a b
  | tie v g i k a => exact .tie v g i k a
  | modp _ a _ => exact a.elim

theorem std_blk (n b Z) : ({ wt := (blk D b).wt, zero := Z } : Cond D.K).Std n b := ⟨fun _ _ _ => rfl, fun _ h => h.elim⟩

theorem P_sheet (r : Ready 𝔱 A 𝔶 S) (𝔞 : LevelAlphabet 𝔱 S) :
    𝔞.P 𝔶 (Cond.locus {} 𝔶 S) = kerOf (gen (hecke (Cond.locus {} 𝔶 S))) fun l => (𝔱.fr n S).theta (hecke (Cond.locus {} 𝔶 S)) (𝔞.op n l) := by
  have := r.line.prime
  obtain ⟨K, _, s, ke⟩ : ∃ (K : Type) (_ : Field K) (s : 𝒰 (OO W) D.K n →+* K), RingHom.ker s = Cond.locus {} 𝔶 S :=
    have := (TowerConstituents.nice r).prime; ⟨FractionRing (_ ⧸ Cond.locus {} 𝔶 S), inferInstance, gen _, TowerConstituents.ker_gen _⟩
  have N : Nice (Cond.locus {} 𝔶 S) (Cond.locus {} 𝔶 S) 𝔶 := { TowerConstituents.nice r with ge := le_rfl }
  obtain ⟨j, e⟩ := exists_gen (g := s.comp (data (OO W) D.K n).toRingHom) (J := hecke (Cond.locus {} 𝔶 S)) (by rw [← RingHom.comap_ker, ke]; rfl)
  rw [← TowerConstituents.kerOf_eq r N ke, ← TowerConstituents.kerOf_char (B := K) j, e]
  refine congrArg _ (funext fun l => ?_)
  obtain ⟨a, c, m, h⟩ := ThetaCoefficients.exists_frac ((𝔱.fr n S).theta (hecke (Cond.locus {} 𝔶 S)) (𝔞.op n l))
  have k (a) : s (data (OO W) D.K n a) = j (gen _ a) := (RingHom.congr_fun e a).symm
  have v := (TowerConstituents.fine N ke.ge ke.le).spec (𝔞 := 𝔞) (l := l) r (TowerConstituents.thU h)
  rw [k, k, ← h, j.map_mul] at v
  exact mul_left_cancel₀ ((map_ne_zero j).2 (mt ThetaCoefficients.gen_eq_zero.1 m)) v

theorem char_meas (dp : S.IsDeep) [CharZero k] {q : 𝕋 (OO W) D.K n →+* B} [IsLocalHom q] [Algebra B k] [IsFractionRing B k] {θ : (𝔷.zetaAlphabet false S).L → k}
    (h : (𝔷.zetaAlphabet false S).Con true b (kerOf ((algebraMap B k).comp q) θ)) (κ : 𝔷.Kind) (T : D.K.Lev) :
    ∃ t : B, t ≠ 0 ∧ ∃ μ : 𝔸 B T.LevelClassGroup, ∀ U a j ok, algebraMap B k (co μ U a j) = algebraMap B k t * θ ⟨(κ, ⟨T, U, a, j⟩), ok⟩ := by
  obtain ⟨M, φ, eg, eρ, si, -⟩ := TowerConstituents.exists_char ((algebraMap B k).comp q) θ
  have oc := h.occurs dp si (by rw [GeometricPointModule.ker, eg, eρ, TowerConstituents.kerOf_char])
  have i : (𝔷.zetaAlphabet false S).OccursInTower (Test.ord.tower n b S 𝔱) M := by
    rw [show Test.ord.tower n b S 𝔱 = tower 𝔱 true n b S by simp only [tower, Test.tower, cond_true]]; exact ⟨si, oc.sub⟩
  have re (K E : Type) [Field K] [Ring E] [Nontrivial E] [Algebra K E] : ∃ f : E →ₗ[K] K, ∀ x, f (algebraMap K E x) = x :=
    ((Algebra.linearMap K E).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap K E).injective)).imp fun _ => LinearMap.congr_fun
  obtain ⟨f, hf⟩ := re M.k (Module.End M.k M.V)
  have inj : Injective (φ.comp (algebraMap B k)) := φ.injective.comp (IsFractionRing.injective B k)
  obtain ⟨m, x, μ, me⟩ := ZetaOperatorFamily.exists_meas dp i q (φ := φ.comp (algebraMap B k)) eg.symm f κ T
  obtain ⟨L, one, mul⟩ : ∃ L : M.k →+ k, (∀ x, L (φ x) = x) ∧ ∀ x y, L (y * φ x) = L y * x := by
    let _ := φ.toAlgebra
    obtain ⟨L, h⟩ := re k M.k
    exact ⟨L.toAddMonoidHom, h, fun x y => by rw [mul_comm y, mul_comm _ x]; exact L.map_smul x y⟩
  obtain ⟨t, ht⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors B) fun i => L (x i)
  choose y hy using ht
  refine ⟨t, nonZeroDivisors.coe_ne_zero t, ∑ i, algebraMap B _ (y i) * μ i, fun U a j ok => ?_⟩
  have e := congrArg L (me U a j ok)
  simp only [comp_apply, eρ, hf, one, map_sum, RingHom.comp_apply, mul] at e
  simp only [e, co_sum, co_smul, map_sum, map_mul, hy, Algebra.smul_def, Finset.mul_sum, mul_assoc]

theorem frac (r : Ready 𝔱 A 𝔶 S) (reg : ∀ κ (T : D.K.Lev), 𝔷.X κ ⊔ S ≤ T → ∀ N ∈ [⊥, CommGroup.torsion T.LevelClassGroup], 𝔷.Reg S κ T N →
    ∀ (B K : Type) [CommRing B] [IsCNL B] [Field K] (g : 𝕋 (OO W) D.K n →+* B) (φ : B →+* K) val (x : K) (μ ν : 𝔸 B T.LevelClassGroup), IsLocalHom g → Injective φ →
    RingHom.ker g = hecke (Cond.locus {} 𝔶 S) → (𝔱.fr n S).Has ((𝔱.fr n S).ord 𝔱.𝔫) (φ.comp g) val → x ≠ 0 →
    (∀ U a j, φ (co μ U a j) = x * val (𝔷.op n S (κ, ⟨T, U, a, j⟩))) →
    (∀ (U : OpenSubgroup T.LevelClassGroup) a j, N ≤ U.toSubgroup → co (μ * ν) U a j = 0) → ∀ (U : OpenSubgroup T.LevelClassGroup) a j, N ≤ U.toSubgroup → co ν U a j = 0) :
    Frac S 𝔷 (hecke (Cond.locus {} 𝔶 S)) := by
  have dp := TowerConstituents.deep r
  have con := LevelAlphabet.con_P (𝔞 := 𝔷.zetaAlphabet false S) (b := n + 1) (𝔮 := Cond.locus {} 𝔶 S) r (nice_of r.unob (std_blk n (n + 1) ∅) TowerConstituents.std n.lt_succ_self le_rfl)
    (r.unob.p_mem (r.unob.at_of_std TowerConstituents.std)).1
  rw [P_sheet r] at con
  have no := TowerConstituents.noeth r
  have li := r.line
  generalize hecke (Cond.locus {} 𝔶 S) = J at *
  obtain ⟨B₂, K, _, _, _, _, _, _, q, val, su, ke, has, con, th⟩ : ∃ (B K : Type) (_ : CommRing B) (_ : IsCNL B) (_ : Field K) (_ : CharZero K) (_ : Algebra B K)
      (_ : IsFractionRing B K) (q : 𝕋 (OO W) D.K n →+* B) (val : (𝔱.fr n S).Ops 𝔱.𝔫 → K), Surjective q ∧ RingHom.ker q = J ∧
      (𝔱.fr n S).Has ((𝔱.fr n S).ord 𝔱.𝔫) ((algebraMap B K).comp q) val ∧
      (𝔷.zetaAlphabet false S).Con true (n + 1) (kerOf ((algebraMap B K).comp q) fun l => val ((𝔷.zetaAlphabet false S).op n l)) ∧
      ∀ X y t, algebraMap B K (q t) * val X = algebraMap B K (q y) → (𝔱.fr n S).Th J X y t := by
    have := li.prime
    obtain ⟨_, -, h⟩ := li.line
    exact ⟨_ ⧸ J, FractionRing (_ ⧸ J), inferInstance, Ser.isCompleteNoetherianLocal_series_quotient this.ne_top, inferInstance, TowerConstituents.charZero_gen li.char, inferInstance, inferInstance, Ideal.Quotient.mk J,
      (𝔱.fr n S).theta J, Ideal.Quotient.mk_surjective, Ideal.mk_ker, h.has, con, fun _ _ _ h => h⟩
  intro B _ _ g _ le κ T l
  have inj := IsFractionRing.injective B₂ K
  have := inj.isDomain
  have := (algebraMap B₂ K).charZero
  have lo := su.isLocalHom
  have : IsLocalHom (algebraMap (OO W) (𝕋 (OO W) D.K n)) := ⟨fun x h => by
    have := h.map (Ser.ev (OO W) fun _ => (0 : OO W)); rwa [AlgHom.commutes] at this⟩
  have hp : (p : B₂) ∈ maximalIdeal _ := map_natCast (q.comp (algebraMap (OO W) _)) p ▸ map_nonunit (q.comp (algebraMap (OO W) _)) _ IsScal.p_mem
  obtain ⟨π, rfl⟩ := factor su (ke.le.trans le)
  have : IsLocalHom π := ⟨su.forall.2 fun x u => (IsUnit.of_map (π.comp q) x u).map q⟩
  obtain ⟨t, ne, μ, e⟩ := su.exists.1 (char_meas dp con κ T)
  replace e (U a j) : algebraMap B₂ K (co μ U a j) = algebraMap B₂ K (q t) * val (𝔷.op n S (κ, ⟨T, U, a, j⟩)) :=
    e U a j ⟨l, nofun, fun _ => ZetaOperatorFamily.isLetter dp (by exact l)⟩
  refine ⟨t, fun m => ne (ke.ge m), measureRingMap π μ, fun U a j => ?_, fun N hN re 𝔭 _ le => noDiv_map hp hN (fun ν => ?_) π 𝔭 (su.forall.2 fun x m => ke.ge (le m))⟩
  · obtain ⟨y, h⟩ := su (co μ U a j)
    exact ⟨y, by rw [coeff_measureMap, ← h, RingHom.comp_apply], th _ _ _ (by rw [h, e])⟩
  · exact reg κ T l N hN re B₂ K q _ val _ μ ν lo inj ke has ((map_ne_zero_iff _ inj).2 ne) e

theorem edge_fine {𝔞 : LevelAlphabet 𝔱 S} {𝔦} (E : 𝔞.Edge A 𝔶 b C 𝔦) {s : 𝒰 (OO W) D.K n →+* k} (e : RingHom.ker s = 𝔦) : TowerConstituents.Fine S 𝔶 s ∧
    TowerConstituents.Fine S (summand 𝔶 C.c C.k) (s.comp (C.constituentSubMap (OO W) D.K).toRingHom) ∧ TowerConstituents.Fine S (summand 𝔶 C.c' C.k') (s.comp (C.other (OO W) D.K).toRingHom) := by
  subst e
  exact ⟨TowerConstituents.fine (nice_of E.whole.unob TowerConstituents.std (std_blk _ (C.c + b) {C.edge}) (Nat.lt_succ_self _) (Set.empty_subset _))
      ((nice_of E.whole.unob TowerConstituents.std (std_blk _ (C.c + b) {C.edge}) (Nat.lt_succ_self _) (Set.empty_subset _)).ge.trans E.eq.ge) E.eq.le,
    have N := nice_of E.ours.unob TowerConstituents.std (std_blk _ b ∅) (Nat.lt_succ_self _) le_rfl; TowerConstituents.fine N (N.ge.trans E.comap_eq_locus.ge) E.comap_eq_locus.le,
    TowerConstituents.fine { TowerConstituents.nice E.other with ge := le_rfl } E.other_eq.ge E.other_eq.le⟩

theorem edge_times {𝔞 : LevelAlphabet 𝔱 S} {𝔦} (E : 𝔞.Edge A 𝔶 b C 𝔦) {s : 𝒰 (OO W) D.K n →+* k} (e : RingHom.ker s = 𝔦) (un : ZetaOperatorFamily.IsUnits u C 𝔶 b) (r) :
    ZetaOperatorFamily.Times u (s.comp (C.data₃ (OO W) D.K).toRingHom) ((𝔷.zetaAlphabet r S).val (summand 𝔶 C.c C.k) (s.comp (C.constituentSubMap (OO W) D.K).toRingHom))
      ((𝔷.zetaAlphabet r S).val (summand 𝔶 C.c' C.k') (s.comp (C.other (OO W) D.K).toRingHom)) ((𝔷.zetaAlphabet r S).val 𝔶 s) := by
  have N : Nice (Cond.locus { zero := {C.edge} } 𝔶 S) 𝔦 𝔶 := by
    rw [E.eq]; exact nice_of (b := n + 1) E.whole.unob ⟨(TowerConstituents.std (D := D)).wt, fun _ h => h.elim⟩ (std_blk _ (C.c + b) {C.edge}) n.lt_succ_self le_rfl
  have := N.prime
  obtain ⟨ω, rfl⟩ := exists_gen e
  obtain ⟨f₀, f₁, f₂⟩ := edge_fine E (TowerConstituents.ker_gen 𝔦)
  simp only [RingHom.comp_assoc]
  rw [f₀.map E.whole.toReady, f₁.map E.ours.toReady, f₂.map E.other]
  exact times_map ω (un.prod r 𝔦 N)

theorem val_incl {R : Type} [CommRing R] (s : 𝒰 (OO W) D.K n →+* R) : (𝔷.zetaAlphabet true S).val 𝔶 s = (𝔷.zetaAlphabet r S).val 𝔶 s ∘ inc 𝔷 r S := rfl

theorem cancel_edge {R V : Type} [CommRing R] [IsLocalRing R] [AddCommGroup V] [Module k V] [Module.Finite k V] {φ : R →+* k}
    {s : 𝒰 (OO W) D.K n →+* ResidueField R} {g : C.𝕋₃ (OO W) D.K →+* R} {val} {ρ₁ ρ : (𝔷.zetaAlphabet r S).L → V} (E : (𝔷.zetaAlphabet true S).Edge A 𝔶 b C (RingHom.ker s))
    (fr : Frac S 𝔷 (hecke (Cond.locus {} (summand 𝔶 C.c' C.k') S))) (hu : ZetaOperatorFamily.IsUnits u C 𝔶 b) (inj : Injective φ) (ov : ∀ r, residue R (g r) = s (C.data₃ (OO W) D.K r))
    (pr : C.prod ⊥ (hecke (Cond.locus {} (summand 𝔶 C.c' C.k') S)) ≤ RingHom.ker g) (has : (𝔱.fr C.k' S).Has ((𝔱.fr _ S).ord 𝔱.𝔫) (g.comp (C.in₂ (OO W) D.K).toRingHom) val)
    (h : ZetaOperatorFamily.IsProd u (φ.comp g) ρ₁ (fun l => φ (val ((𝔷.zetaAlphabet r S).op _ l))) ρ) : ∃ d, subst d φ (ρ ∘ inc 𝔷 r S) = ρ₁ ∘ inc 𝔷 r S ∧
      subst d (residue R) ((𝔷.zetaAlphabet true S).val 𝔶 s) = (𝔷.zetaAlphabet true S).val (summand 𝔶 C.c C.k) (s.comp (C.constituentSubMap (OO W) D.K).toRingHom) := by
  have e (t) : residue R (g (C.in₂ (OO W) D.K t)) = s (C.other (OO W) D.K (data (OO W) D.K _ t)) :=
    (ov _).trans (congrArg s (AlgHom.congr_fun (C.data₃_comp (O := OO W) (D := D)).2.2 t))
  have ker (t) (m : t ∈ hecke (Cond.locus {} (summand 𝔶 C.c' C.k') S)) : g (C.in₂ (OO W) D.K t) = 0 := pr (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ m)))
  have un (t) (m : t ∉ hecke (Cond.locus {} (summand 𝔶 C.c' C.k') S)) : IsUnit (g (C.in₂ (OO W) D.K t)) := by
    rw [← residue_ne_zero_iff_isUnit, e]; exact fun z => m (E.other_eq.le z)
  have t := edge_times E rfl hu r
  rw [← show (residue R).comp g = s.comp (C.data₃ (OO W) D.K).toRingHom from RingHom.ext ov] at t
  rw [val_incl (r := r), val_incl (r := r)]
  refine cancel_two (TowerConstituents.deep E.other) fr inj ker un h t (fun l y t th => ?_) fun l y t th => ?_
  · obtain ⟨j, hj⟩ := exists_gen (g := φ.comp (g.comp (C.in₂ (OO W) D.K).toRingHom)) (J := hecke (Cond.locus {} (summand 𝔶 C.c' C.k') S))
      (le_antisymm (fun t z => by_contra fun m => ((un t m).map φ).ne_zero z) fun t m => (congrArg φ (ker t m)).trans φ.map_zero)
    have H := has.map φ
    rw [← hj] at H
    rw [RingHom.comp_assoc, ← hj, RingHom.comp_apply, RingHom.comp_apply, ← th, j.map_mul]
    exact congrArg _ (congrFun (E.other.line.unique j H) _)
  · exact (congrArg (· * _) (e t)).trans (((edge_fine E rfl).2.2.spec (𝔞 := 𝔷.zetaAlphabet r S) (l := l) E.other (TowerConstituents.thU th)).trans (e y).symm)

end CancellationLemmas₂
end ArtinAllFields.EF.RankInduction₂.Purity₃
