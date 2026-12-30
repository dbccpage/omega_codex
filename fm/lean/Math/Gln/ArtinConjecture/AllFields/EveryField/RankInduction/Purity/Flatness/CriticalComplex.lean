import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Flatness.Ribbon
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Constituents
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ThetaDeformationDefs
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.FlatPurity
open CategoryTheory IsLocalRing Gal
open Pat (OO)
variable {R U : Type} [CommRing R] [CommRing U]

theorem at_gen (J : Ideal U) [J.IsPrime] : At J (gen J) := ⟨isUnit_iff_ne_zero.trans ThetaCoefficients.gen_eq_zero.not, ThetaCoefficients.exists_frac⟩

theorem At.comap [IsLocalRing R] {J : Ideal U} {g : U →+* R} (h : At J g) : (maximalIdeal R).comap g = J := Ideal.ext fun _ => h.unit.not_left

theorem At.res [IsLocalRing R] {J : Ideal U} [J.IsPrime] {g : U →+* R} (h : At J g) : ∃ ψ : _ →+* ResidueField R, ψ.comp (gen J) = (residue R).comp g :=
  (at_gen J).lift _ (fun _ z => (residue_eq_zero_iff _).2 (h.comap.ge (ThetaCoefficients.gen_eq_zero.1 z))) fun _ n => (h.unit.2 n).map (residue R)

theorem frac_eq {k : Type} [Field k] {s : U →+* k} {Y : Ideal U} (hs : RingHom.ker s = Y) {a c a' c' v} (n : c' ∉ Y) (e : s c' * v = s a') (m : a * c' - a' * c ∈ Y) :
    s c * v = s a := by
  subst hs
  simp only [RingHom.mem_ker, map_sub, map_mul] at m
  exact mul_left_cancel₀ (a := s c') n (by linear_combination s c * e - m)

variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n b : ℕ} {S : D.K.Lev} {𝔱 : ComplexChoices W D}
  {𝔶 𝔭 : Ideal (𝒰 (OO W) D.K n)}
section
variable {𝔣 : Frame W n S} {𝔫 : Sh.Num D.K} (τ : 𝔣.Tower 𝔫) (g : 𝕋 (OO W) D.K n →+* R)

theorem op_htpy {X Y : 𝔣.Ops 𝔫} (h : ∀ᶠ i in Pat.StageUltrafilter₃, ((X - Y) i).Null) : ArtinAllFields.OperatorCalculus.Htpy (𝔣.op τ g X) (𝔣.op τ g Y) :=
  Sh.patchOp_htpy 𝔫.X (𝔫.lev S) (g.comp 𝔣.x) _ ⊥ X Y (InductionComplexes.frame_ae 𝔣 g) h _

theorem hecke_zero {v} (h : v ∈ S.primes) (k) : (𝔫.hecke _ S _ v k : 𝔣.Ops 𝔫) = 0 := funext fun i => by rw [Sh.Num.hecke, Sh.Oper.hecke, if_pos ⟨v, h, rfl⟩]; rfl

seal Sh.Num.cx Sh.Num.op Sh.Num.sharp

theorem op_scal (a : Sh.StageRingProduct (Sh.TruncatedStageRing 𝔣.Λ)) : 𝔣.op τ g (fun i => a i • 1) = g.comp 𝔣.x a • 𝔣.op τ g 1 := TowerConstituents.op_smul ..

theorem frameComplex_perfect_and_bounded (dp : S.IsDeep) {u} (h : 𝔫.IsFin 𝔣.y.st u τ) : Sh.Perf (p : R) (𝔣.cx τ g) ∧ ∃ b, ∀ i > b, Subsingleton ((𝔣.cx τ g).X i) := by
  obtain ⟨b, w⟩ := (h.isTower (InductionComplexes.frame_datum_valid_of_isDeep 𝔣 dp)).within
  exact ⟨h.perf (InductionComplexes.frame_datum_valid_of_isDeep 𝔣 dp) (InductionComplexes.frame_ae 𝔣 g) (.inl rfl), b, TowerConstituents.above _ _ _ _ w⟩

open scoped Fr in
theorem noeth {f : OO 𝔣.Λ →+* R} (h : f.Finite) : IsNoetherianRing R := by
  let := f.toAlgebra
  have : Module.Finite (OO 𝔣.Λ) R := h
  exact .of_finite (OO 𝔣.Λ) R
end
seal Frame.cx Frame.op Frame.theta Frame.ord ComplexChoices.crit ComplexChoices.comp Sh.Num.hecke LevelAlphabet.val Cond.locus

section
variable (𝔞 : LevelAlphabet 𝔱 S) (τ : (𝔱.fr n S).Tower 𝔱.𝔫)
abbrev criticalComplexFamily : HeckeComplexFamily (𝕋 (OO W) D.K n) 𝔞.L (HIx S) ((𝔱.fr n S).Ops 𝔱.𝔫) :=
  ⟨fun g => (𝔱.fr n S).cx τ g, fun g => (𝔱.fr n S).op τ g, Sh.top (n + 1) 𝔱.𝔫.K, 𝔞.ops n, fun a => (uT _ _ n).rev a.1.1 a.2⟩

theorem polys_le {Z s} (l : Z ⊆ s) (h : ∀ i, 𝔞.ops n (.inr i) ∈ s) : (𝔱.fr n S).polys Z ≤ .closure (s ∪ {X | (criticalComplexFamily 𝔞 τ).Scal X}) := by
  refine Subring.closure_le.2 ?_
  rintro T (m | ⟨v, k, rfl⟩ | ⟨a, rfl⟩)
  · exact Subring.subset_closure (.inl (l m))
  · by_cases m : v ∈ S.primes
    · rw [hecke_zero m]; exact Subring.zero_mem _
    · exact Subring.subset_closure (.inl (h (⟨⟨v, fun w => m (w.mem S)⟩, m⟩, k)))
  · exact Subring.subset_closure (.inr fun R _ g => ⟨_, op_scal τ g a⟩)

theorem comm_letter {X} (h : (𝔱.fr n S).IsLetter X) : (criticalComplexFamily 𝔞 τ).Comm X := fun _ _ g i => op_htpy τ g (h.comm i.1.1.1 i.2)

theorem comm_ops (l) : (criticalComplexFamily 𝔞 τ).Comm (𝔞.ops n l) := by
  obtain l | l := l
  exacts [comm_letter 𝔞 τ (𝔞.letter n l), fun _ _ g i => (𝔱.fr n S).hecke_comm τ g l.1.1.1 i.1.1.1 l.2 i.2]

theorem eigen_iff {g : _ →+* R} {val} : (criticalComplexFamily 𝔞 τ).Eigen g val ↔ (𝔱.fr n S).Eigen g val := ⟨fun h v m k => h (⟨v, m⟩, k), fun h i => h i.1.1 i.1.2 i.2⟩

theorem on_iff {g : _ →+* R} {e val} : (criticalComplexFamily 𝔞 τ).HasProjectedEigenvector g e val ↔ (𝔱.fr n S).CutsOutRankOneEigenmodule τ g e val := (eigen_iff 𝔞 τ).and .rfl
theorem has_iff {g : _ →+* R} {val} : (criticalComplexFamily 𝔞 τ).Has g val ↔ (𝔱.fr n S).Has τ g val := (eigen_iff 𝔞 τ).and .rfl

theorem above_iff [IsLocalRing R] {J : Ideal (𝕋 (OO W) D.K n)} [J.IsPrime] (line : (𝔱.fr n S).IsLine 𝔱.𝔫 J) {g : _ →+* R} (h : At J g) {val} :
    Above g (gen J) ((𝔱.fr n S).theta J) val ↔ (𝔱.fr n S).Has ((𝔱.fr n S).ord 𝔱.𝔫) ((residue R).comp g) (residue R ∘ val) := by
  refine ⟨fun ⟨ψ, a, b⟩ => ?_, fun k => ?_⟩
  · obtain ⟨e, -, k⟩ := line.line
    rw [show (residue R).comp g = ψ.comp (gen J) from RingHom.ext a, show residue R ∘ val = ψ ∘ (𝔱.fr n S).theta J from funext b]
    exact k.has.map ψ
  · obtain ⟨ψ, e⟩ := h.res
    rw [← e] at k
    exact ⟨ψ, RingHom.congr_fun e.symm, congrFun (line.unique ψ k)⟩

theorem family_le [i : IsLocalRing R] {J} {g : _ →+* R} (h : 𝔱.IsPt n b S g) (no : IsNoetherianRing g.range) (ag : At J g) (w : g (uT _ _ n).w = 0) :
    𝔱.family n b S J 1 ≤ RingHom.ker g := fun r m => by
  simp only [ComplexChoices.family, Ideal.mem_iInf] at m
  exact m R _ i g h no ag.comap ((pow_one _).trans w)

variable (b) in
structure FamilyHypotheses₂ (J : Ideal (𝕋 (OO W) D.K n)) : Prop where
  ribbonData : IsRibbon (uT _ D.K n).w (𝔱.family n b S J) J
  noeth : IsNoetherianRing (_ ⧸ ⨅ m, 𝔱.family n b S J m)
  ker : ∀ m, rel₀ _ n S ⊔ relWt _ n (blk D b) ≤ 𝔱.family n b S J m
  ex : ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsArtinianRing R] (g : 𝕋 (OO W) D.K n →+* R) m, (maximalIdeal R).comap g = J → 𝔱.family n b S J m ≤ RingHom.ker g →
    ∃ (e : _ →₀ R) (val : _), (∀ T ∈ e.support, T ∈ (𝔱.fr n S).polys (𝔞.set n)) ∧ (𝔱.fr n S).CutsOutRankOneEigenmodule (𝔱.crit n b S) g e val ∧
      (𝔱.fr n S).Has ((𝔱.fr n S).ord 𝔱.𝔫) ((residue R).comp g) (residue R ∘ val)
end

variable {𝔞 : LevelAlphabet 𝔱 S} (G : 𝔞.Generic A 𝔶 b) (inn : Inner ((blk D b).locus 𝔶 S) 𝔭 𝔶)
include G inn

theorem exists_frac {X} (m : X ∈ (𝔱.fr n S).polys (𝔞.set n)) :
    ∃ a, ∃ c ∉ hecke 𝔭, (𝔱.fr n S).Th (hecke (Cond.locus {} 𝔶 S)) X a c ∧ (𝔱.fr n S).Th (hecke ((blk D b).locus 𝔶 S)) X a c := by
  have r := G.toReady
  have := TowerConstituents.noeth r
  have i : Inner (Cond.locus {} 𝔶 S) 𝔭 𝔶 := ⟨TowerConstituents.nice_sheet r inn.toNice, inn.char, inn.t, inn.rigid⟩
  have hZ : ∀ T ∈ 𝔞.set n, (𝔱.fr n S).IsLetter T := Set.forall_mem_range.2 (𝔞.letter n)
  obtain ⟨a, c, k, e⟩ := r.line.defAt (TowerConstituents.deep r) (TowerConstituents.nice r).prime (TowerConstituents.nice r).ge hZ (i.smooth r.base r.level r.unob (r.unob.at_of_std TowerConstituents.std) rfl).1 m
  exact ⟨a, c, k, e, ThetaCoefficients.th_mono (TowerConstituents.deep r) r.line G.lineY (Ideal.comap_mono (TowerConstituents.sheet_le r (TowerConstituents.at_blk r b))) hZ m e⟩

variable (alone : 𝔞.Alone 𝔶 b 𝔭) (good : ¬ 𝔞.Bad 𝔶 b 𝔭)
include alone good

theorem crit_alone {M : GeometricPointModule _ 𝔞.L} (s : M.Simple) (k : rel₀ _ n S ⊔ relWt _ n (blk D b) ≤ RingHom.ker M.g) (w : M.g (uT (OO W) D.K n).w = 0)
    (sub : Sub ((𝔱.fr n S).cx (𝔱.crit n b S) M.g) (fun l => (𝔱.fr n S).op _ M.g (𝔞.ops n l)) (M.full S)) (l : M.ker ≤ 𝔞.P 𝔶 𝔭) :
    𝔞.P 𝔶 ((blk D b).locus 𝔶 S) ≤ M.ker := by
  have r := G.toReady
  have fx : fixed (OO W) n b S ≤ RingHom.ker M.g := sup_le k ((Ideal.span_singleton_le_iff_mem _).2 w)
  have con (o τ) (e : tower 𝔱 o n b S = τ) (h : Sub ((𝔱.fr n S).cx τ M.g) (fun l => (𝔱.fr n S).op τ M.g (𝔞.ops n l)) (M.full S)) : 𝔞.Con o b M.ker := by
    subst e; exact ⟨M, ⟨s, fx, h⟩, rfl⟩
  obtain h | h := sub_tri (ρ := M.full S) (eq_top_mono (Algebra.adjoin_mono (Set.range_subset_iff.2 fun l => ⟨.inl l, rfl⟩)) s) (𝔞.ops n)
    (𝔱.triangle (TowerConstituents.deep r) G.fits M.g (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero).isUnit k w) sub
  · exact alone.le r inn (con true _ (cond_true ..) h) l
  · obtain ⟨M', o, e⟩ := LevelAlphabet.con_P (𝔞 := 𝔞) r inn.toNice inn.char
    exact (good ⟨M', (con false _ (cond_false ..) h).occurs (TowerConstituents.deep r) o.simple (l.trans e.ge), e⟩).elim

set_option maxHeartbeats 800000 in
theorem ok {Y : Ideal _} (hY : (blk D b).locus 𝔶 S = Y) [Y.IsPrime] [(hecke Y).IsPrime] [𝔭.IsPrime] (F : FamilyHypotheses₂ b 𝔞 (hecke Y)) :
    (criticalComplexFamily 𝔞 (𝔱.crit n b S)).Ok ((𝔱.fr n S).polys (𝔞.set n)) (uT _ D.K n).w (𝔱.family n b S (hecke Y)) (hecke Y) (hecke 𝔭) (gen (hecke Y)) ((𝔱.fr n S).theta (hecke Y))
      ((gen 𝔭).comp (data (OO W) D.K n).toRingHom) (𝔞.val 𝔶 (gen 𝔭)) ((gen Y).comp (data (OO W) D.K n).toRingHom) (𝔞.val 𝔶 (gen Y)) := by
  have r := G.toReady
  have line := G.lineY
  have N := r.unob.nice (TowerConstituents.at_blk r b)
  have N' := TowerConstituents.nice_sheet r inn.toNice
  have := line.noeth (TowerConstituents.deep r) N.prime (TowerConstituents.all_le_iff.1 N.ge).1
  have reg := (inn.smooth (Y := (blk D b).locus 𝔶 S) r.base r.level r.unob (TowerConstituents.at_blk r b) rfl).1
  rw [hY] at line reg
  refine ⟨fun _ _ g => (𝔱.fr n S).exists_opHom _ g, fun _ _ _ _ g x => (𝔱.fr n S).exists_iso _ g x, fun R _ g u => ?_, F.ribbonData, F.noeth, reg, at_gen _, TowerConstituents.charZero_gen inn.char,
    fun _ => ThetaCoefficients.gen_eq_zero (J := 𝔭), fun _ => (ThetaCoefficients.gen_eq_zero (J := Y)).2, TowerConstituents.ops_mem r,
    polys_le 𝔞 (𝔱.crit n b S) (Z := 𝔞.set n) (s := Set.range (𝔞.ops n)) (Set.range_subset_iff.2 fun l => ⟨.inl l, rfl⟩) fun _ => ⟨_, rfl⟩,
    comm_ops 𝔞 _, fun X l => ?_, fun l => ?_, fun R _ _ _ g m ag k => ?_, fun R _ _ _ g val ag k no w h ab => ?_, fun M s k w sub l => ?_⟩
  · obtain ⟨c, h⟩ := 𝔱.isFin (TowerConstituents.deep r) G.fits _ (.tail _ (.head _))
    exact (frameComplex_perfect_and_bounded _ g (TowerConstituents.deep r) h).imp_left fun h => ⟨_, u p (Fact.out : p.Prime).ne_zero, h⟩
  · obtain ⟨e, su, h⟩ := line.line
    exact ThetaCoefficients.val_mul h su (Set.forall_mem_range.2 (𝔞.letter n)) _ (TowerConstituents.ops_mem r l) X
  · obtain ⟨a, c, k, e, e'⟩ := exists_frac G inn (TowerConstituents.ops_mem r (.inl l))
    rw [hY] at e'
    have y := hY.trans (TowerConstituents.ker_gen Y).symm
    exact ⟨a, c, k, e', (TowerConstituents.fine N' (N'.ge.trans (TowerConstituents.ker_gen 𝔭).ge) (TowerConstituents.ker_gen 𝔭).le).spec r (TowerConstituents.thU e),
      (TowerConstituents.fine N' ((TowerConstituents.sheet_le r (TowerConstituents.at_blk r b)).trans y.le) (y.ge.trans inn.ge)).spec r (TowerConstituents.thU e)⟩
  · obtain ⟨e, val, su, h, o⟩ := F.ex R g m ag.comap k
    exact ⟨e, val, (on_iff 𝔞 _).2 h, su, (above_iff line ag).2 o⟩
  · rw [has_iff] at h
    exact family_le ⟨inferInstance, (le_iInf F.ker).trans k, val, h, (above_iff line ag).1 ab⟩ no ag w
  · have := crit_alone G inn alone good s ((le_iInf F.ker).trans k) w sub l
    rwa [hY] at this

theorem main (F : FamilyHypotheses₂ b 𝔞 (hecke ((blk D b).locus 𝔶 S))) : Flat (𝔱.family n b S (hecke ((blk D b).locus 𝔶 S))) 𝔭 ∧
    ∀ (R : Type) [CommRing R] [IsLocalRing R] (s : 𝒰 (OO W) D.K n →+* ResidueField R) (g : 𝕋 (OO W) D.K n →+* R) m, RingHom.ker s = (blk D b).locus 𝔶 S →
      (∀ r, residue R (g r) = s (data _ _ n r)) → 𝔱.family n b S (hecke ((blk D b).locus 𝔶 S)) m ≤ RingHom.ker g →
      ∃ val, 𝔞.Deforms 𝔶 b (𝔱.crit n b S) s g val ∧ 𝔞.Cuts (𝔱.crit n b S) g val ∧
        ∀ X ∈ (𝔱.fr n S).polys {X | (𝔱.fr n S).IsLetter X}, ∃ a, ∃ c ∉ hecke 𝔭, g c * val X = g a := by
  have r := G.toReady
  have := inn.prime
  have := G.lineY.prime
  have := (r.unob.nice (TowerConstituents.at_blk r b)).prime
  have H := (ok G inn alone good rfl F).main
  refine ⟨fun m => (H m).1, fun R _ _ s g m hs ov k => ?_⟩
  obtain ⟨R₁, _, g₁, e, val, h, su, H⟩ := (H m).2
  obtain ⟨ψ, eg, th, rg⟩ := H R g (fun r => by rw [ov]; exact SetLike.ext_iff.1 hs _) k
  replace h := ((on_iff 𝔞 _).1 h).map ψ
  rw [eg] at h
  refine ⟨_, ⟨ov, (F.ker m).trans k, h.has, fun X mX a c u => ?_⟩, ⟨_, h, fun X i => su X (Finsupp.support_mapRange i)⟩,
    fun X i => rg X (polys_le 𝔞 (𝔱.crit n b S) (Z := {X | (𝔱.fr n S).IsLetter X}) (s := {X | (criticalComplexFamily 𝔞 (𝔱.crit n b S)).Comm X})
      (fun _ h => comm_letter 𝔞 (𝔱.crit n b S) h) (fun i => comm_ops 𝔞 (𝔱.crit n b S) (.inr i)) i)⟩
  obtain ⟨a', c', nc, e, e'⟩ := exists_frac G inn mX
  have := th X mX a' c' e'
  rw [ov, ov] at this
  exact frac_eq hs (fun i => nc (inn.ge i)) this (TowerConstituents.sheet_le r (TowerConstituents.at_blk r b) (u a' c' e))

end ArtinAllFields.EF.RankInduction₂.Purity₃.FlatPurity
