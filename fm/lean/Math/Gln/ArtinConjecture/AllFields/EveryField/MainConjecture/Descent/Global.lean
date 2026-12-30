import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Descent.Global.Local
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Descent.Global.Lift
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.TupleDescent
open NumberField Filter
open ArtinSoluble (QPlace GQ)
open ArtinSoluble.Z.PadicHeckeCharacter (pt recip)
open ArtinSoluble.C.Zeta (pl)

namespace GlobalBaseChange
open ThetaMeasures.Desc hiding Carries
variable {p n : ℕ} [Fact p.Prime] {K L : CharactersWithLocalConditions.Fld} [NumberField K] [NumberField L] {ι : PadicAlgCl p ≃+* ℂ} {ρ : DworkFamily.St.Rep p (n + 1)} {b c : ℝ} {A : AutomorphicTensorProduct.Isob K} {S₀ : Finset ℕ}

variable (ι ρ c A) in
def Matches : Prop := ∀ᶠ v in cofinite, FrobAt ι K ρ v (scale v c (AutomorphicTensorProduct.satI A v))

theorem ae_off : ∀ᶠ v : RamanujanSelberg.Pl K in cofinite, (p : 𝓞 K) ∉ v.asIdeal := (One.off_cofinite K {p}).mono fun _ h => h p (by simp) Fact.out

theorem Matches.eq (h : Matches ι ρ c A) {π : AutomorphicRepresentationsGL.Cusp K _} (s : ∀ P : QPlace, P.char ≠ p → SatAt ι ρ π P) (e : b + c = -n / 2) : A = {AutomorphicTensorProduct.cf (π.twAbs b) n.succ_pos} := by
  refine AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds CyclicBaseChange.Top.inn K _ _ ?_
  filter_upwards [h, ae_off (p := p)] with v h off
  refine (Multiset.map_injective (mul_left_injective₀ ?_) (One.frobAt_unique h (frobAt_of_satAt s off e).2)).trans (Multiset.singleton_bind ..).symm
  exact Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos (Desc26G.q_pos v) _).ne'

theorem inf_tw (π : AutomorphicRepresentationsGL.Cusp K (Fin n)) (z τ) : (π.twAbs z).inf τ = (π.inf τ).map (· + z) := by
  have W (π) := (AutomorphicRepresentationsGL.GaloisRepresentationBasics.wtOps (TotallyRealFunctoriality.CentralCharacterParameters.bas LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal) K n π).1 τ
  rw [(W _).1, (W _).1, (W _).2.2.2.2.1]
  simp [AutomorphicRepresentationsGL.pz, add_right_comm]

structure Lifts (π : AutomorphicRepresentationsGL.Cusp K (Fin (n + 1))) (τ : AutomorphicRepresentationsGL.Cusp L (Fin (n + 1))) : Prop where
  wt {a} : τ.Wt (fun _ => a) → π.Wt fun _ => a
  flat {P} : (τ.loc (pl L P)).Sph → Flat (π.par (WeilDeligneTheory.ptV K (pl K P)))
  tr {P} (w : (pt K P).W) : w.1 ∈ DworkFamily.St.Gal L → ∃ m, tr π P w = tr τ P ⟨w, m⟩

theorem lifts [IsTotallyComplex K] {k} (t : SolubleTowers.PrimeCyclicTowerLe k K L) (le : K ≤ L) {σ : AutomorphicRepresentationsGL.Cusp K _} {τ : AutomorphicRepresentationsGL.Cusp L _} (u : AutomorphicTensorProduct.Unit {AutomorphicTensorProduct.cf σ n.succ_pos})
    (h : ∀ B, AutomorphicTensorProduct.WBC le {AutomorphicTensorProduct.cf σ n.succ_pos} B → B = {AutomorphicTensorProduct.cf (τ.twAbs b) n.succ_pos}) : Lifts (σ.twAbs (-b : ℝ)) τ := by
  obtain ⟨B, u', w, res, inf⟩ := ArtinSoluble.X.CyclicBaseChange₂.Tower.exists_exact t le _ auxComplex u
  obtain rfl := h B w
  have one (x : WeilDeligneTheory.Pt) (π : AutomorphicRepresentationsGL.Cusp x.k _) : LocalLanglandsCorrespondence.parI x {AutomorphicTensorProduct.cf π n.succ_pos} = π.par x := Multiset.singleton_bind ..
  refine ⟨fun h φ => ?_, fun {P} h => ?_, fun {P} w m => ?_⟩
  · obtain ⟨ψ, rfl⟩ : ∃ ψ : L →+* ℂ, ψ.comp (AutomorphicRepresentationsGL.incl le) = φ :=
      have ⟨ψ, e⟩ := RegularReciprocity.QuadraticExtensionGalois.emb_ext K φ
      ⟨ψ.comp (algebraMap L _), RingHom.ext e⟩
    have : (τ.twAbs b).inf ψ = σ.inf (ψ.comp (AutomorphicRepresentationsGL.incl le)) := by simpa only [BaseChangeAndInduction.isobaricInfinitesimalCharacter, Multiset.singleton_bind] using inf ψ
    refine ⟨(h ψ).1, .trans ?_ (h ψ).2⟩
    simp [inf_tw, ← this]
  · have := flat_down le u u' res (v := pl K P) (w := pl L P) ((AutomorphicTensorProduct.placeBelow_eq_iff₃ le _ _).2 (Ideal.ext fun _ => .rfl))
    change Flat (LocalLanglandsCorrespondence.parI (WeilDeligneTheory.ptV L _) _) → Flat (LocalLanglandsCorrespondence.parI (WeilDeligneTheory.ptV K _) _) at this
    rw [one (WeilDeligneTheory.ptV L _), one (WeilDeligneTheory.ptV K _), par_tw (WeilDeligneTheory.ptV L _)] at this
    rw [par_tw (WeilDeligneTheory.ptV K _)]
    exact (this ((Flat.of_unr ((sph_iff (WeilDeligneTheory.ptV L _) τ).1 h)).shift _)).shift _
  obtain ⟨e, f, -, q, d, -⟩ := WeilDeligneTheory.weil.sub (pt K P) (pt L P) ⟨le, rfl⟩
  have m := e.ge ⟨w.2, m⟩
  have : WeilDeligneTheory.chP _ (LocalLanglandsCorrespondence.parI (pt L P) _) w = WeilDeligneTheory.chP _ (LocalLanglandsCorrespondence.parI (pt K P) _) (1⁻¹ * w * 1) := (congrFun (res P.1 P.2) w).trans (dif_pos m)
  rw [one (pt L P), one (pt K P), par_tw (pt L P), inv_one, one_mul, mul_one] at this
  refine ⟨m, ?_⟩
  rw [tr_eq, tr_eq, weilParameterAtPlace, par_tw (pt K P), shift_shift, GaloisLifts.TameLevel.Lo.parameterCharacter_shift, ← this, weilParameterAtPlace]
  conv_rhs => rw [← add_neg_cancel_left b (-n / 2), ← shift_shift, GaloisLifts.TameLevel.Lo.parameterCharacter_shift]
  congr 1
  change ((pt K P).q : ℂ) ^ (_ : ℂ) = ((pt L P).q : ℂ) ^ (_ : ℂ)
  rw [q, d _ m, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Int.cast_mul, Int.cast_natCast, mul_assoc]

variable (rep : DworkFamily.St.IsRep K ρ) (unr : ∀ Q : Ideal CharactersWithLocalConditions.Zb, Q.IsMaximal → DworkFamily.St.Off S₀ Q → RegularReciprocity.St.UnrAt K Q ρ)
include rep unr

theorem Matches.up (h : Matches ι ρ c A) {le : K ≤ L} {B} (bc : AutomorphicTensorProduct.WBC le A B) : Matches ι ρ c B := by
  let _ := ArtinGalois.alg le
  filter_upwards [bc, (BCStep.tendsto_under (E := K) (L := L)).eventually (h.and (One.off_cofinite K S₀))] with w bc ⟨h, off⟩
  have e : AutomorphicTensorProduct.und le w = w.under (𝓞 K) := (AutomorphicTensorProduct.placeBelow_eq_iff₃ le _ _).2 (Ideal.ext fun _ => .rfl)
  have : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨rfl⟩
  have q := Ideal.absNorm_pow_inertiaDeg (w.under (𝓞 K)).asIdeal w.asIdeal
  convert One.frobAt_up le ι rep w (fun Q m e => unr Q m fun l a b k => off l a b (by rw [e]; simpa using k)) _ h using 1
  rw [bc, AutomorphicTensorProduct.fd, e, scale, RamanujanSelberg.q, ← q, Nat.log_pow (HeightOneSpectrum.one_lt_absNorm _), Nat.cast_pow, ← Desc26G.rpow_comm (Nat.cast_nonneg _)]
  simp [scale, mul_pow, RamanujanSelberg.q]

theorem exists_matches [IsTotallyComplex K] {wt t} (h : Towers K (Carries ι ρ wt t)) : ∃ (c : ℝ) (A : AutomorphicTensorProduct.Isob K), AutomorphicTensorProduct.Unit A ∧ Matches ι ρ c A := by
  obtain ⟨S₁, h⟩ := h.split
  obtain ⟨S, ⟨c, sh⟩, sph, mt⟩ := desc26G_holds ι K (insert p (S₀ ∪ S₁)) ρ totCx rep (fun Q m o => unr Q m fun l a => o l (by simp [a])) fun T T' pr dj => by
    rw [Finset.disjoint_insert_right, Finset.disjoint_union_right] at dj
    obtain ⟨m, t, pos, tw, nf, π, -, s, -⟩ := h T T' pr dj.2.2
    obtain ⟨b, u⟩ := (AutomorphicRepresentationsGL.cusps _ _ π).2.2.2.2.2.2 n.succ_pos
    obtain ⟨f, -, sat, -⟩ := RamanujanSelberg.up (t m) ⟨⟨_, π.twAbs b⟩, n.succ_pos, u⟩
    have fr (v off) := frobAt_of_satAt (v := v) (fun P o => (s P o).2) off (add_sub_cancel b _)
    have sph : ArtinGalois.Aut.Sph f.φ := ae_off.mono fun v o => ⟨_, sat v (fr v o).1⟩
    have key (v : RamanujanSelberg.Pl (t m)) (o : (p : 𝓞 (t m)) ∉ v.asIdeal) : ∃ a, ArtinGalois.Aut.IsobaricHasSatakeParameter ⟨1, fun _ => f, fun _ => -n / 2 - b⟩ v a ∧ FrobAt ι _ ρ v a :=
      ⟨_, ⟨_, fun _ => ⟨_, BCStep.cuspForm_self_mem_span f.cusp sph, f.cusp.ne, sat v (fr v o).1⟩, (Fin.sum_univ_one fun _ => _).symm⟩, (fr v o).2⟩
    refine ⟨m, t, pos, tw, nf, ⟨1, fun _ => f, fun _ => -n / 2 - b⟩, ⟨_, fun _ => rfl⟩, fun _ => sph, fun v ⟨l, a, k⟩ => key v fun o => dj.1 ?_, ae_off.mono key⟩
    obtain ⟨P, rfl⟩ := exists_qPlace_eq_place v
    rwa [← (natCast_mem_place_iff_char_eq Fact.out).1 o, (natCast_mem_place_iff_char_eq (pr l a)).1 k]
  choose σ u lk using fun i => RamanujanSelberg.down K (S.f i)
  refine ⟨c, Finset.univ.val.map fun i => AutomorphicTensorProduct.cf (σ i) (S.f i).pos, Multiset.forall_mem_map_iff.2 fun i _ => u i, ?_⟩
  filter_upwards [(One.off_cofinite K _).mono mt, eventually_all.2 sph] with v ⟨a, sa, fr⟩ ex
  choose s sat using ex
  convert fr
  refine One.satake_parameter_unique₂ sph ⟨s, fun i => ⟨_, BCStep.cuspForm_self_mem_span (S.f i).cusp (sph i), (S.f i).cusp.ne, sat i⟩, ?_⟩ sa
  rw [scale, AutomorphicTensorProduct.satI, Multiset.bind_map, Multiset.map_bind]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sh i, ← ((RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds K _ _ _ v (lk i)).1 _ (sat i)).2]
  rfl

end GlobalBaseChange
open GlobalBaseChange

theorem descend {p n : ℕ} [Fact p.Prime] {K : CharactersWithLocalConditions.Fld} [NumberField K] [NumberField.IsTotallyComplex K] {ι : PadicAlgCl p ≃+* ℂ} {ρ : DworkFamily.St.Rep p (n + 1)} {wt t} (rep : DworkFamily.St.IsRep K ρ)
    (unr : ∃ S₀ : Finset ℕ, ∀ P : QPlace, P.char ∉ S₀ → RegularReciprocity.St.UnrAt K P.ideal ρ) (h : Towers K (Carries ι ρ wt t)) :
    ∃ π : AutomorphicRepresentationsGL.Cusp K (Fin (n + 1)), (π.Wt fun _ => wt) ∧ (∀ P : QPlace, P.char ≠ p → RegularReciprocity.St.UnrAt K P.ideal ρ → SatAt ι ρ π P) ∧
      ∀ (P : QPlace) (w : (pt K P).W), WeilDeligneTheory.deg K P.ideal w ≠ 0 → tr π P w = if P.char = p then t P w else ι (ρ w).1.trace := by
  obtain ⟨S₀, unr⟩ := unr
  replace unr (Q : Ideal CharactersWithLocalConditions.Zb) (m : Q.IsMaximal) (o : DworkFamily.St.Off S₀ Q) : RegularReciprocity.St.UnrAt K Q ρ := unr ⟨Q, m⟩ fun a =>
    o _ a (QPlace.char_prime _) ((mem_ideal (P := ⟨Q, m⟩) (QPlace.char_prime _)).2 rfl)
  obtain ⟨c, A, u, mt⟩ := exists_matches rep unr h
  have same {L : CharactersWithLocalConditions.Fld} [NumberField L] (le : K ≤ L) {τ} (s) (B) (bc : AutomorphicTensorProduct.WBC le A B) := (mt.up rep unr bc).eq (π := τ) s (sub_add_cancel _ c)
  obtain ⟨m, L, -, tw, _, τ, w, s, -⟩ := h.split.choose_spec ∅ ∅ (by simp) (by simp)
  obtain ⟨k, tw⟩ := twN ⟨tw.1, fun i lt => (tw.2 i lt).imp fun _ h => ⟨h.1, h.2.1⟩⟩
  have le := (SolubleTowers.twF.1 _ _ _ tw).1
  obtain ⟨σ, rfl⟩ := single le tw u (same le fun P o => (s P o).2)
  have lf := lifts tw le u (same le fun P o => (s P o).2)
  refine ⟨_, lf.wt w, (and_iff_right_of_imp fun h P o u => ?_).2 fun P w d => ?_⟩
  · exact satAt_of_tr rep u o (lf.flat ((sph_iff (pt (L m) P) τ).2 (satAt_iff.1 (s P o).2).1)) fun P o w d => (h P w d).trans (if_neg o)
  obtain ⟨m, L, tw, fix, _, τ, -, s, wild⟩ := h.fixed P w d
  obtain ⟨k, tw⟩ := twN tw
  have le := (SolubleTowers.twF.1 _ _ _ tw).1
  obtain ⟨_, e⟩ := (lifts tw le u (same le fun P o => (s P o).2)).tr w fix
  rw [e]
  split_ifs with o
  · exact wild P o _
  · exact tr_of_satAt (ThetaMeasures.Desc.One.isRep_up le rep) (s P o).1 (s P o).2 _

end ArtinAllFields.EF.MC.TupleDescent
