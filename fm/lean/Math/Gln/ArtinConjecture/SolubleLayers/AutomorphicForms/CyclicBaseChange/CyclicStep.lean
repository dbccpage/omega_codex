import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CyclicBaseChange.GlobalModel
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CyclicBaseChange.Clifford
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CyclicBaseChange.LocalCharacterIdentity
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CyclicBaseChange.Independence
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
noncomputable section
open MeasureTheory Filter Matrix NumberField Topology
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ opR trR)
open scoped SimpleTraceFormula SimpleTraceFormula.SpectralComparison
namespace ArtinSoluble.X.CyclicBaseChange₂
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions BaseChangeAndInduction LocalLanglandsCorrespondence
open AutomorphicTensorProduct hiding Pl
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)

namespace Step
variable {x y : Pt} {n m : ℕ} {θ φ : G → ℂ} {S T : Multiset (Cl x)} {a : Cl x}

abbrev ws (S : Multiset (Cl x)) : G → ℂ := (S.map (wc x)).sum

theorem fam (x : Pt) : ∃ ψ, LocalLanglandsCorrespondence.Pre ψ (ReciprocityFamily x) ∧ Span (ReciprocityFamily x) ∧ Tot (ReciprocityFamily x) := ⟨_, LocalLanglandsCorrespondence.M.rf LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal x _ (WeilDeligneTheory.psi'.std x).2⟩

theorem iso (s : AllCuspidal S) : IC x (BaseChangeAndInduction.rk S) (ws S) ∧ ∀ T, AllCuspidal T → m1 x (ws S * dv (ws T)) = BaseChangeAndInduction.ip S T := by
  obtain ⟨ψ, p, -⟩ := fam x
  have := LocalLanglandsCorrespondence.M.is x ψ _ p (S, ws S) (.base _ ⟨s, rfl⟩)
  exact ⟨this.1.2, fun T t => (this.2.2 (T, ws T) (.base _ ⟨t, rfl⟩)).2.symm⟩

theorem cuspidal_of_singleton_support (h : LocalLanglandsCorrespondence.Sp (ReciprocityFamily x) ({a}, θ)) : Cu a ∧ θ = wc x a := by
  obtain ⟨ψ, p, s, t⟩ := fam x
  simpa [ReciprocityFamily, AllCuspidal] using LocalLanglandsCorrespondence.M.ri LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal x ψ _ p s t _ h

theorem sp (h : Cu a) : LocalLanglandsCorrespondence.Sp (ReciprocityFamily x) ({a}, wc x a) := .base _ (by simpa [ReciprocityFamily, AllCuspidal])

theorem weilCharacter_twist (h : Cu a) {χ : Chr x} (c : Continuous χ) : wc x a * chQ x χ = wc x (BaseChangeAndInduction.tw χ a) := (cuspidal_of_singleton_support ((sp h).tw _ χ c)).2

theorem onto (h : IrC x n θ) : ∃ a, (Cu a ∧ θ = wc x a) ∧ dm a = n :=
  let ⟨ψ, p, s, _⟩ := fam x; ((LocalLanglandsCorrespondence.M.ce x ψ _ p s).1 n θ h).imp fun _ => .imp_left cuspidal_of_singleton_support

theorem irr (h : Cu a) : IrC x (dm a) (wc x a) := continuous_galois_character_reciprocity.irC_wc LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal (LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal x).choose_spec h

theorem ic (h : IrC x n θ) : IC x n θ := ((galA x n 0 θ 0).2.1 h).2.1

theorem one (h : IC x n θ) : θ 1 = n := ((galA x n 0 θ 0).1 h).1

theorem exists_eq_sum_weilCharacter (h : IC x n θ) : ∃ S : Multiset (Cl x), AllCuspidal S ∧ θ = ws S := by
  obtain ⟨M, ir, rfl, -⟩ := ((galA x n 0 θ 0).1 h).2.2.2.1
  clear h
  induction M using Multiset.induction_on with
  | empty => exact ⟨0, by simp [AllCuspidal], rfl⟩
  | cons b M ih =>
    rw [Multiset.forall_mem_cons] at ir
    obtain ⟨S, c, e⟩ := ih ir.2
    obtain ⟨a, h, -⟩ := onto ir.1
    exact ⟨a ::ₘ S, Multiset.forall_mem_cons.2 ⟨h.1, c⟩, by simp [e, h.2, ws]⟩

open Classical in
theorem innerProduct_eq_sum_count {U : Finset (Cl x)} (h : S.toFinset ⊆ U) (T) : BaseChangeAndInduction.ip S T = ∑ a ∈ U, S.count a * T.count a :=
  (Finset.sum_multiset_map_count _ _).trans (Finset.sum_subset h fun a _ n => by simp_all)

theorem eq_of_pair (h : IC x n θ) (k : IC x m φ) (a : m1 x (θ * dv θ) = m1 x (φ * dv φ)) (b : m1 x (θ * dv φ) = m1 x (φ * dv φ)) : θ = φ := by
  classical
  obtain ⟨S, s, rfl⟩ := exists_eq_sum_weilCharacter h
  obtain ⟨T, t, rfl⟩ := exists_eq_sum_weilCharacter k
  simp only [(iso s).2 _ s, (iso s).2 _ t, (iso t).2 _ t, innerProduct_eq_sum_count (U := S.toFinset ∪ T.toFinset) Finset.subset_union_left,
    innerProduct_eq_sum_count (U := S.toFinset ∪ T.toFinset) Finset.subset_union_right] at a b
  zify at a b
  have : ∑ c ∈ S.toFinset ∪ T.toFinset, (S.count c - T.count c : ℤ) ^ 2 = 0 := by
    simp only [sub_sq]; simp only [sq, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, a, b]; ring
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _] at this
  refine congrArg _ (Multiset.ext' fun c => ?_)
  by_cases m : c ∈ S.toFinset ∪ T.toFinset
  · simpa [sub_eq_zero] using this c m
  · simp at m; simp [m]

theorem isCharacter_restrict (le : x.IsLocalExtension y) (h : IC x n θ) : IC y n (WeilDeligneTheory.restrictConjCharacter y.W 1 θ) := ((galA x n 0 θ 0).2.2.2.2.2.2.2 y le).1 h

theorem meets (le : x.IsLocalExtension y) (h : IC y n θ) (pos : 0 < n) : ∃ a, Cu a ∧ m1 y (θ * dv (WeilDeligneTheory.restrictConjCharacter y.W 1 (wc x a))) ≠ 0 := by
  obtain ⟨S, s, rfl⟩ := exists_eq_sum_weilCharacter h
  obtain ⟨b, m⟩ := Multiset.exists_mem_of_ne_zero (s := S) fun e => pos.ne' (by simpa [e, ws] using (one h).symm)
  obtain ⟨_, φ, ir, ne⟩ := ((galA x 0 _ 0 _).2.2.2.2.2.2.2 y le).2.2 (irr (s b m))
  obtain ⟨a, ⟨c, rfl⟩, -⟩ := onto ir
  obtain ⟨T, t, e⟩ := exists_eq_sum_weilCharacter (isCharacter_restrict le (ic ir))
  rw [e, show wc y b = ws {b} by simp [ws], (iso t).2 _ (by simpa [AllCuspidal] using s b m)] at ne
  refine ⟨a, c, ?_⟩
  rw [e, (iso s).2 _ t]
  have z : ∀ S T : Multiset (Cl y), BaseChangeAndInduction.ip S T ≠ 0 ↔ ∃ a ∈ S, a ∈ T := by simp [BaseChangeAndInduction.ip, Multiset.sum_eq_zero_iff]
  exact (z _ _).2 ⟨b, m, by simpa using (z _ _).1 ne⟩

theorem isobaricWeilCharacter_eq_sum (x : Pt) (A : Isob x.k) : wI x A = ws (x := x) (isobaricSupport A x.v) := rect.isobaricChar_eq_sum_isobaricSupport LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal BaseChangeAndInduction.Main.glob LocalLanglandsCorrespondence.M.rs x A

theorem isCharacter_isobaricWeilCharacter (x : Pt) (A : Isob x.k) : IC x (AutomorphicTensorProduct.rank A) (wI x A) := by
  rw [isobaricWeilCharacter_eq_sum, ← BaseChangeAndInduction.CuspFormLocalComponents₂.rank_isobaricSupport A x.v]; exact (iso (x := x) (BaseChangeAndInduction.CuspFormLocalComponents₂.allCuspidal_isobaricSupport A x.v)).1

theorem support_isobaricWeilCharacter_of_supercuspidal (x : Pt) {τ : Cusp x.k (Fin n)} (h : AutomorphicRepresentationsGL.SC (τ.loc x.v)) : isobaricSupport {cf τ h.1} x.v = {localComponentClass τ x.v} ∧ wI x {cf τ h.1} = wc x (cl (τ.loc x.v)) := by
  have e : isobaricSupport {cf τ h.1} x.v = {localComponentClass τ x.v} := (Multiset.singleton_bind _ _).trans (LocalHarmonicAnalysis.LinkedSegments.Cu.supp ⟨_, _, h, rfl⟩)
  exact ⟨e, by rw [isobaricWeilCharacter_eq_sum, e]; exact Multiset.sum_singleton _⟩

end Step
variable {k k' : IntermediateField ℚ (AlgebraicClosure ℚ)} [NumberField k] [NumberField k'] {d n : ℕ} {s σ η} (C : AutomorphicRepresentationsGL.CycExt k k' d s σ η) {v : Pl k} {w : Pl k'}
  {P : Ideal Zb} (hP : P.IsMaximal) {A B : Isob k} {A' B' : Isob k'} {θ φ : G → ℂ}
local notation "𝐱" => PolarisedDeformation.pt k P hP
local notation "𝐲" => PolarisedDeformation.pt k' P hP
local notation "𝐫" => restrictConjCharacter (Pt.W (PolarisedDeformation.pt k' P hP)) 1

theorem res_eq_of_shintani (hd : d.Prime) (tc : IsTotallyComplex k) {e : SimpleTraceFormula.LocalCyclicExtension (pl k hP) (pl k' hP) d} (o : Over C e) {π π' : Rp (GLv (Fin n) (𝐱).v)}
    {R : Rp (GLv (Fin n) (pl k' hP))} (good : R.Good) (sc : AutomorphicRepresentationsGL.SC π) (sc' : AutomorphicRepresentationsGL.SC π') (h : ShintaniIdentity e π R) (h' : ShintaniIdentity e π' R) : 𝐫 (wc 𝐱 (cl π')) = 𝐫 (wc 𝐱 (cl π)) := by
  let χ : (Fv k (pl k hP))ˣ →* ℂˣ := η.loc _
  have cont : Continuous χ := η.loc_cont _
  have pow : χ ^ d = 1 := MonoidHom.ext fun x => (congrArg (· ^ d) (η.loc_apply _ x)).trans ((SimpleTraceFormula.eta k k' d s σ η C hd tc).2.2.2.2.2.2.1 _)
  have iff : ∀ g : GLv (Fin n) (pl k hP), IsNorm e g.val.det ↔ χ g.det = 1 := fun g => (isNorm_iff C hd tc o g.det).trans (η.loc_apply _ g.det).symm.congr_left
  have key {π π' : Rp (GLv (Fin n) (𝐱).v)} (sc : AutomorphicRepresentationsGL.SC π) (sc' : AutomorphicRepresentationsGL.SC π') {c}
      (eq : ∀ g : GLv (Fin n) (pl k hP), SimpleTraceFormula.Ell g → IsNorm e g.val.det → SimpleTraceFormula.chr π' g = c * SimpleTraceFormula.chr π g) : 𝐫 (wc 𝐱 (cl π')) = 𝐫 (wc 𝐱 (cl π)) := by
    obtain ⟨j, f, hf⟩ := twist_of_chr (u := pl k hP) sc sc' cont hd.pos pow fun g a b => eq g a ((iff g).2 b)
    refine .trans (congrArg _ (.symm ?_)) (res_eta C hP hd o.ov j)
    exact (Step.weilCharacter_twist (x := 𝐱) ⟨_, _, sc, rfl⟩ (χ := (χ ^ j :)) (cont.pow j)).trans
      (congrArg _ ((BaseChangeAndInduction.tw_cl _ π).trans (LocalHarmonicAnalysis.ClassTwistDual.class_eq_of_iso ⟨f, fun g y => (f.map_smul _ _).trans (hf g y).symm⟩)))
  obtain ⟨c, a | a⟩ := ShintaniIdentity.chr e hd.pos good sc sc' h h' (by
    have := NeZero.of_pos hd.pos
    simp only [iff]
    exact (isOpen_discrete {z : rootsOfUnity d ℂ | z.1 = 1}).preimage
      ((cont.comp (GeneralLinearGroup.continuous_det (n := Fin n))).subtype_mk fun g => DFunLike.congr_fun pow g.det)) fun _ => ell_norm C hd tc o
  exacts [key sc sc' a, (key sc' sc a).symm]

theorem pair_irr (hd : d.Prime) (tc : IsTotallyComplex k) (o : ov C.le (𝐱).v = {(𝐲).v}) {a : Cl 𝐱} (cu : Cu a) (u : AutomorphicTensorProduct.Unit A) (u' : AutomorphicTensorProduct.Unit A') (h : WBC C.le A A') :
    m1 𝐲 (wI 𝐲 A' * dv (𝐫 (wc 𝐱 a))) = m1 𝐲 (𝐫 (wI 𝐱 A) * dv (𝐫 (wc 𝐱 a))) := by
  have le : (𝐱).IsLocalExtension 𝐲 := ⟨C.le, rfl⟩
  induction a using (measure dm).wf.induction generalizing A A' with | _ a ih
  obtain ⟨n, hn, τ, T, χ, mk, sc, cont, eq⟩ : ∃ (n : ℕ) (hn : 0 < n) (τ T : _) (χ : Chr 𝐱), Marked C hn τ T ∧ AutomorphicRepresentationsGL.SC (τ.loc (pl k hP)) ∧ Continuous χ ∧
    Multiset.map (BaseChangeAndInduction.tw χ) (isobaricSupport {cf τ hn} (pl k hP)) = {a} := ⟨_, exists_marked_tw (v := pl k hP) (a := a) C hd tc cu⟩
  let π : Rp (GLv (Fin n) (𝐱).v) := τ.loc (pl k hP)
  have cπ : Cu (cl π) := ⟨_, _, sc, rfl⟩
  have e2 : wI 𝐱 ({cf τ hn} : Isob k) = wc 𝐱 (cl π) := (Step.support_isobaricWeilCharacter_of_supercuspidal 𝐱 (τ := τ) sc).2
  obtain rfl : BaseChangeAndInduction.tw χ (cl π) = a := Multiset.singleton_inj.1 ((congrArg (Multiset.map (BaseChangeAndInduction.tw χ)) (Step.support_isobaricWeilCharacter_of_supercuspidal 𝐱 (τ := τ) sc).1).symm.trans eq)
  have dim {n} {π : Rp (GLv (Fin n) (𝐱).v)} (h : AutomorphicRepresentationsGL.SC π) : dm (cl π) = n := (LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card h.2.1).trans (Fintype.card_fin n)
  suffices e : wI 𝐲 ({cf T hn} : Isob k') = 𝐫 (wc 𝐱 (cl π)) by
    have := pair_eq C hP hd o u u' h (by simpa [AutomorphicTensorProduct.Unit] using mk.down) (by simpa [AutomorphicTensorProduct.Unit] using mk.up) mk.bc cont
    rwa [e, e2, show 𝐫 (wc 𝐱 (cl π)) * 𝐫 (chQ 𝐱 χ) = 𝐫 (wc 𝐱 (cl π) * chQ 𝐱 χ) by ext g; by_cases m : g ∈ (𝐲).W <;> simp [WeilDeligneTheory.restrictConjCharacter, subgroupExtendByZero₃, m],
      Step.weilCharacter_twist cπ cont] at this
  have uτ : AutomorphicTensorProduct.Unit {cf τ hn} := by simpa [AutomorphicTensorProduct.Unit] using mk.down
  have uT : AutomorphicTensorProduct.Unit {cf T hn} := by simpa [AutomorphicTensorProduct.Unit] using mk.up
  have ic : IC 𝐲 n _ := Step.isCharacter_isobaricWeilCharacter 𝐲 ({cf T hn} : Isob k')
  obtain ⟨b, cb, ne⟩ := Step.meets le ic hn
  have ge : ¬ dm b < dm (cl π) := fun lt => lt.ne' (dim_eq_of_res C hP hd o (Step.irr cπ) (Step.irr cb) (e2 ▸ (ih b
    (lt.trans_eq (Nat.cast_injective ((Step.one (Step.ic (Step.weilCharacter_twist cπ cont ▸ ((galA 𝐱 _ 0 _ 0).2.1 (Step.irr cπ)).2.2.2.1 χ cont))).symm.trans
      (Step.one (Step.ic (Step.irr cu)))))) cb uτ uT mk.bc).symm.trans_ne ne))
  obtain ⟨_, φ, hφ, sum⟩ := res_le C hP hd o uτ uT mk.bc (Step.irr cb) ne
  obtain ⟨S, cS, rfl⟩ := Step.exists_eq_sum_weilCharacter hφ
  have deg := congrFun sum 1
  rw [Pi.add_apply, Step.one ic, Step.one (Step.iso cS).1, Step.one (Step.isCharacter_restrict le (Step.ic (Step.irr cb))), ← Nat.cast_add, Nat.cast_inj] at deg
  rw [dim (π := π) sc] at ge
  obtain rfl : S = 0 := Multiset.eq_zero_of_forall_notMem fun c m => (cS c m).pos.ne'
    (Multiset.sum_eq_zero_iff.1 (show BaseChangeAndInduction.rk S = 0 by omega) _ (Multiset.mem_map_of_mem _ m))
  obtain ⟨m, ρ, sρ, rfl⟩ := cb
  obtain rfl : n = m := deg.trans (dim sρ)
  replace sum := sum.trans (add_zero _)
  obtain ⟨e, o⟩ := exists_le (v := pl k hP) (w := pl k' hP) C hd tc o
  exact sum.trans (res_eq_of_shintani C hP hd tc o (π := π) (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good T _) sc sρ (mk.shintaniIdentity_of_marked C hd tc o) (shintani_of_restriction C hP hd tc o sρ mk.up sum))

theorem restriction_of_weakBaseChange (hd : d.Prime) (tc : IsTotallyComplex k) {A : Isob k} {A' : Isob k'} (u : AutomorphicTensorProduct.Unit A) (u' : AutomorphicTensorProduct.Unit A') (h : WBC C.le A A') : TotallyRealFunctoriality.IsWeilRestriction A A' := by
  intro P hP
  refine (em _).elim (fun o => ?_) fun o => res_split C hP hd tc o u u' h
  have sq := pair_eq C hP hd o u u' h u u' h (χ := 1) continuous_const
  have irr := fun a c => pair_irr C hP hd tc o (a := a) c u u' h
  have le : (PolarisedDeformation.pt k P hP).IsLocalExtension (PolarisedDeformation.pt k' P hP) := ⟨C.le, rfl⟩
  have hX := Step.isCharacter_isobaricWeilCharacter (PolarisedDeformation.pt k P hP) A
  have hY := Step.isCharacter_isobaricWeilCharacter (PolarisedDeformation.pt k' P hP) A'
  have hR := Step.isCharacter_restrict le hX
  rw [((galA _ 0 0 0 0).2.2.2.2.2.2.2 _ le).2.1 1 C.le, MonoidHom.one_comp, ((galA _ _ 0 _ 0).1 hY).2.2.2.2.2.2.2, ((galA _ _ 0 _ 0).1 hR).2.2.2.2.2.2.2] at sq
  refine Step.eq_of_pair hY hR sq ?_
  have add {x y : Pt} (le : x.IsLocalExtension y) {n θ} (h : IC y n θ) (S : Multiset (Cl x)) (c : AllCuspidal S) :
      m1 y (θ * dv (WeilDeligneTheory.restrictConjCharacter y.W 1 (Step.ws S))) = (S.map fun a => m1 y (θ * dv (WeilDeligneTheory.restrictConjCharacter y.W 1 (wc x a)))).sum := by
    have ic {m φ} (k : IC x m φ) := (((galA y _ _ _ _).1 h).2.2.2.2.1 ((galA y _ 0 _ 0).1 (Step.isCharacter_restrict le k)).2.2.1).2.1
    induction S using Multiset.induction_on with
    | empty => exact .trans (congrArg _ (by ext; simp [dv, WeilDeligneTheory.restrictConjCharacter, subgroupExtendByZero₃, Step.ws])) (galA y 0 0 0 0).2.2.2.1
    | cons a S ih =>
      replace c := Multiset.forall_mem_cons.1 c
      rw [Multiset.map_cons, Multiset.sum_cons, ← ih c.2, ← (((galA y _ _ _ _).1 (ic (Step.ic (Step.irr c.1)))).2.2.2.2.1 (ic (Step.iso c.2).1)).2.2]
      congr 1; ext g; by_cases m : g ∈ y.W <;> simp [dv, WeilDeligneTheory.restrictConjCharacter, subgroupExtendByZero₃, Step.ws, m, mul_add]
  obtain ⟨S, c, e⟩ := Step.exists_eq_sum_weilCharacter hX
  have := (add le hY S c).trans ((congrArg _ (Multiset.map_congr rfl fun a m => irr a (c a m))).trans (add le hR S c).symm)
  rwa [← e] at this

end ArtinSoluble.X.CyclicBaseChange₂
