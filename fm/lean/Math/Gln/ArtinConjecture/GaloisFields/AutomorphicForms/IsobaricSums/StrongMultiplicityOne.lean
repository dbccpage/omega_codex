import Gln.ArtinConjecture.GaloisFields.Statements.FamilySystems.Defs
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.NewtonUniqueness
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.WeakTransfers
import Gln.Functoriality.SmallRank.Assembly.CuspForms.Main
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.DensityTheorem
set_option autoImplicit false
open NumberField Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.RealExponentMultiplicityOne
open ArtinGalois.Pair ArtinGalois.Aut
variable {F : Type} [Field F] [NumberField F]

theorem rep_ex (f : RamanujanSelberg.Form F) : ∃ π : AutomorphicRepresentationsGL.Cusp F (Fin f.n), π.Unitary ∧
    ∀ v a, RamanujanSelberg.Sat v f.φ a → ∃ α, AutomorphicRepresentationsGL.HeckeM (π.loc v) α ∧ AutomorphicRepresentationsGL.ms α = a := by
  obtain ⟨⟨⟨k, π⟩, hk, hu⟩, hn, hd, -⟩ := RamanujanSelberg.dnF F f
  dsimp only at hn
  subst hn
  refine ⟨π, hu, fun v a ha => ?_⟩
  obtain ⟨h1, h2⟩ := hd v a ha
  obtain ⟨-, -, he, hs⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds F f.n π v
  obtain ⟨α, hα⟩ := he.1 h1
  exact ⟨α, hα, (hs α hα).symm.trans h2⟩

def rep (f : RamanujanSelberg.Form F) : AutomorphicRepresentationsGL.Cusp F (Fin f.n) := (rep_ex f).choose

def mem (S : RamanujanSelberg.RealIsobaricSum F) (i : Fin S.r) : RankinSelbergTheory.GammaVerticalStrips.CuspAnyRank F := ⟨(S.f i).n, (rep (S.f i)).twAbs (S.x i : ℂ)⟩

theorem eventually_sm_mem_eq_map_satake (S : RamanujanSelberg.RealIsobaricSum F) (h : ∀ i, Sph (S.f i).φ) (i : Fin S.r) : ∀ᶠ v in cofinite,
    RankinSelbergTheory.GammaVerticalStrips.sm (mem S i) v = (sat (S.f i).φ v).map (fun z : ℂ => z * ((RamanujanSelberg.q v ^ (-(S.x i)) : ℝ) : ℂ)) := by
  obtain ⟨T, β, hβ⟩ := RankinSelbergTheory.GammaVerticalStrips.ex_sat (mem S i).2
  filter_upwards [h i, T.finite_toSet.compl_mem_cofinite] with v ⟨a, ha⟩ hv
  have hb : AutomorphicRepresentationsGL.HeckeM ((mem S i).2.loc v) (β v) := hβ v (by simpa using hv)
  obtain ⟨α, hα, he⟩ := (rep_ex (S.f i)).choose_spec.2 v a ha
  have e1 : RankinSelbergTheory.GammaVerticalStrips.sm (mem S i) v = AutomorphicRepresentationsGL.ms (β v) := RankinSelbergTheory.GammaVerticalStrips.ms_eq_of_heckeM (Classical.epsilon_spec ⟨_, hb⟩) hb
  have e2 := RankinSelbergTheory.GammaVerticalStrips.satake_multiset_twAbs hα hb
  have e2 := he.symm.trans (e2.trans (RankinSelbergTheory.GammaVerticalStrips.multiset_mul_const (β v) _))
  rw [e1, ArtinGaloisProofs.WeakTransferDataEquality.sat_eq (S.f i) ha, e2, Multiset.map_map]
  have hq : (SymplecticTransfer.qv v : ℂ) = ((RamanujanSelberg.q v : ℝ) : ℂ) := by simp [SymplecticTransfer.qv, RamanujanSelberg.q]
  have hp := ArtinGaloisProofs.WeakTransferDataEquality.q_pos v
  refine (Multiset.map_id' _).symm.trans (Multiset.map_congr rfl fun z _ => ?_)
  simp only [Function.comp]
  rw [hq, Complex.ofReal_cpow hp.le, Complex.ofReal_neg, Complex.cpow_neg, mul_assoc, mul_inv_cancel₀, mul_one]
  exact fun e => (by exact_mod_cast hp.ne' : ((RamanujanSelberg.q v : ℝ) : ℂ) ≠ 0) ((Complex.cpow_eq_zero_iff _ _).1 e).1

def tot (S : RamanujanSelberg.RealIsobaricSum F) (v : RamanujanSelberg.Pl F) : Multiset ℂ :=
  ∑ i, (sat (S.f i).φ v).map (fun z : ℂ => z * ((RamanujanSelberg.q v ^ (-(S.x i)) : ℝ) : ℂ))

theorem ps_tot (S : RamanujanSelberg.RealIsobaricSum F) (v : RamanujanSelberg.Pl F) (m : ℕ) : ps (tot S v) m = isobaricSumDatum S v m := by
  rw [tot, ArtinGaloisProofs.WeakTransferDataEquality.ps_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [cuspFormDatum, ps, Multiset.map_map, Function.comp_def, mul_pow]
  rw [Multiset.sum_map_mul_right, mul_comm, ← Complex.ofReal_pow, ← Real.rpow_natCast,
    ← Real.rpow_mul (ArtinGaloisProofs.WeakTransferDataEquality.q_pos v).le, neg_mul]

theorem zero_tot (S : RamanujanSelberg.RealIsobaricSum F) (v : RamanujanSelberg.Pl F) (h : ∀ i, ∃ a, RamanujanSelberg.Sat v (S.f i).φ a) : (0 : ℂ) ∉ tot S v := by
  refine ArtinGaloisProofs.WeakTransferDataEquality.zero_sum _ _ fun i _ e => ?_
  obtain ⟨a, ha⟩ := h i
  obtain ⟨z, hz, h0⟩ := Multiset.mem_map.1 e
  rw [ArtinGaloisProofs.WeakTransferDataEquality.sat_eq _ ha] at hz
  refine mul_ne_zero (fun e0 => ArtinGaloisProofs.WeakTransferDataEquality.sat_zero (S.f i).cusp.ne ha (e0 ▸ hz)) ?_ h0
  exact_mod_cast (Real.rpow_pos_of_pos (ArtinGaloisProofs.WeakTransferDataEquality.q_pos v) _).ne'

theorem exp_zero {n : ℕ} (hn : 0 < n) {π : AutomorphicRepresentationsGL.Cusp F (Fin n)} {x : ℝ} (h : π.Unitary)
    (h' : (π.twAbs (x : ℂ)).Unitary) : x = 0 := by
  obtain ⟨s, hs, c⟩ := h
  obtain ⟨t, ht, d⟩ := h'
  have e := congrArg Complex.re ((π.twAbs (x : ℂ)).cen_unique d (π.cen_twAbs _ c))
  rw [Complex.add_re, hs, ht, Fintype.card_fin] at e
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, zero_add] at e
  have hd := (AutomorphicRepresentationsGL.dK_pos (K := F)).ne'
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp_all

theorem sig_inv {a b : ℕ} (ha : 0 < a) {P : AutomorphicRepresentationsGL.Cusp F (Fin a)} {Q : AutomorphicRepresentationsGL.Cusp F (Fin b)} {x y : ℝ}
    (hP : P.Unitary) (hQ : Q.Unitary)
    (e : (⟨b, Q.twAbs (y : ℂ)⟩ : RankinSelbergTheory.GammaVerticalStrips.CuspAnyRank F) = ⟨a, P.twAbs (x : ℂ)⟩) :
    y = x ∧ (⟨b, Q⟩ : RankinSelbergTheory.GammaVerticalStrips.CuspAnyRank F) = ⟨a, P⟩ := by
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 e
  have h := eq_of_heq h
  have h1 : Q = P.twAbs ((x - y : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, sub_eq_add_neg, ← RankinSelbergTheory.GammaVerticalStrips.tw_tw, ← h, RankinSelbergTheory.GammaVerticalStrips.tw_tw, add_neg_cancel, RankinSelbergTheory.GammaVerticalStrips.tw_zero]
  have h2 := exp_zero ha hP (h1 ▸ hQ)
  refine ⟨by linarith, ?_⟩
  rw [h1, h2, Complex.ofReal_zero, RankinSelbergTheory.GammaVerticalStrips.tw_zero]

theorem near_of (f g : RamanujanSelberg.Form F) (hf : Sph f.φ) (hg : Sph g.φ)
    (e : (⟨g.n, rep g⟩ : RankinSelbergTheory.GammaVerticalStrips.CuspAnyRank F) = ⟨f.n, rep f⟩) : Near f g := by
  have h : ∀ f : RamanujanSelberg.Form F, Sph f.φ → ∀ᶠ v in cofinite, RankinSelbergTheory.GammaVerticalStrips.sm (⟨f.n, rep f⟩ : RankinSelbergTheory.GammaVerticalStrips.CuspAnyRank F) v = sat f.φ v := by
    intro f hf
    filter_upwards [hf] with v ⟨a, ha⟩
    obtain ⟨α, hα, he⟩ := (rep_ex f).choose_spec.2 v a ha
    rw [ArtinGaloisProofs.WeakTransferDataEquality.sat_eq f ha, ← he]
    exact RankinSelbergTheory.GammaVerticalStrips.ms_eq_of_heckeM (Classical.epsilon_spec ⟨_, hα⟩) hα
  filter_upwards [h f hf, h g hg] with v h1 h2
  intro m _
  rw [cuspFormDatum, cuspFormDatum, ← h1, ← h2, e]

theorem strong_multiplicity_one_isobaric (S S' : RamanujanSelberg.RealIsobaricSum F) (h : ∀ i, Sph (S.f i).φ) (h' : ∀ i, Sph (S'.f i).φ)
    (H : EqAtAlmostAllPlaces (isobaricSumDatum S) (isobaricSumDatum S')) :
    ∃ e : Fin S.r ≃ Fin S'.r, ∀ i, S'.x (e i) = S.x i ∧ Near (S.f i) (S'.f (e i)) := by
  have E : Finset.univ.val.map (mem S) = Finset.univ.val.map (mem S') := by
    refine RankinSelbergTheory.GammaVerticalStrips.multiset_eq_of_eventually_sum_sm_eq RankinSelbergTheory.Main.part _ _ _ rfl (fun x hx => ?_) ?_
    · rcases Multiset.mem_add.1 hx with hx | hx <;> obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hx
      · exact (S.f i).pos
      · exact (S'.f i).pos
    · filter_upwards [H, eventually_all.2 h, eventually_all.2 h', eventually_all.2 (eventually_sm_mem_eq_map_satake S h),
        eventually_all.2 (eventually_sm_mem_eq_map_satake S' h')] with v hv a a' b b'
      have t : tot S v = tot S' v := ArtinGaloisProofs.WeakTransferDataEquality.eq_of_ps (zero_tot S v a) (zero_tot S' v a')
        fun m hm => by rw [ps_tot, ps_tot, hv m hm]
      simp only [Multiset.map_map, Function.comp_def, b, b', ← Finset.sum_eq_multiset_sum]
      exact t
  obtain ⟨σ, hσ⟩ := RankinSelbergTheory.GammaVerticalStrips.fin_equiv (mem S) (mem S') E
  refine ⟨σ, fun i => ?_⟩
  obtain ⟨e1, e2⟩ := sig_inv (S.f i).pos (rep_ex (S.f i)).choose_spec.1
    (rep_ex (S'.f (σ i))).choose_spec.1 (hσ i)
  exact ⟨e1, near_of _ _ (h i) (h' (σ i)) e2⟩

end ArtinGaloisProofs.RealExponentMultiplicityOne

theorem ArtinGalois.BaseChangeLemmaOfInputs.strongMultiplicityOneOfInputs_holds : ArtinGalois.BaseChangeLemmaOfInputs.StrongMultiplicityOneOfInputs := fun _ F _ _ S S' h h' H => ArtinGaloisProofs.RealExponentMultiplicityOne.strong_multiplicity_one_isobaric S S' h h' H
