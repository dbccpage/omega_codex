import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Statement
import Gln.Functoriality.SmallRank.LFunctions.ClassConverseTheorem.LocalPadding
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.ShiftedData
open NumberField Filter Matrix
noncomputable section
namespace CyclicBaseChange.ConverseTheoremDominance
open AutomorphicRepresentationsGL WeilDeligneTheory
open AutomorphicComparison (Rp GLv ParabolicInducedSpace)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp dm IsGenericClass)
open LocalHarmonicAnalysis.GeometricLemma (nx)
open AutomorphicTensorProduct (ψv)
open BaseChangeAndInduction BaseChangeAndInduction.Cv

theorem hg_add {x : Pt} (θ : ℝ) (M N : Multiset (Cl x × ℕ)) : hg θ (M + N) = hg θ M + hg θ N := by
  simp [hg, Multiset.map_add, Multiset.sum_add]

theorem sum_sing {ι α : Type*} (s : Finset ι) (f : ι → α) : ∑ i ∈ s, ({f i} : Multiset α) = s.val.map f := by
  have := Multiset.sum_map_singleton (s.val.map f)
  rwa [Multiset.map_map] at this

variable {k : CharactersWithLocalConditions.Fld} [NumberField k] {S : Finset (AutomorphicTensorProduct.Pl k)}

theorem members_split {ι : Type} [Fintype ι] [DecidableEq ι] (J : Finset ι) {v : AutomorphicTensorProduct.Pl k} {D P : Multiset (Cl (ptV k v))}
    (a : ι → Cl (ptV k v)) (hs : (D + P).bind supp = ∑ i, supp (a i)) (hP : P.bind supp = P)
    (hJ : D.bind supp = ∑ i ∈ J, supp (a i)) (hc : ∀ i ∉ J, supp (a i) = {a i}) :
    (Finset.univ.val.map a) = J.val.map a + P := by
  rw [Multiset.add_bind, hP, hJ, ← Finset.sum_add_sum_compl J] at hs
  have e := add_left_cancel hs
  rw [Finset.sum_congr rfl fun i hi => hc i (Finset.mem_compl.1 hi), sum_sing] at e
  rw [e, ← sum_sing, ← sum_sing, ← sum_sing, Finset.sum_add_sum_compl]

theorem concl_dom (h : LocDom) (Gl : BaseChangeAndInduction.Glob) (Ex : BaseChangeAndInduction.LocalExponentBounds) {n p : ℕ} (hn : 1 ≤ n) {φ : CD S n} {b : ℝ} (hb : φ.Bd b)
    {A : ℕ → ℝ} {L : ℝ} (hL : 2 ≤ L) (hR : ((n + p : ℕ) : ℝ) / 2 + 1 ≤ L) (gA : ∀ j < p, b + L < A j)
    (gAA : ∀ j < p, ∀ j' < p, j ≠ j' → L < |A j - A j'|) [IsCMField k] {b0 : ℝ}
    (hb0 : ∀ v i, |cen ((pk (paddedConverseDatum φ A p) v).c i)| ≤ b0) (C : UnitaryConverseTheorem.Concl (datum (paddedConverseDatum φ A p) b0 hb0).P) :
    ∃ B : AutomorphicTensorProduct.Isob k, AutomorphicTensorProduct.rank B = n ∧ φ.Concl B ∧ ∀ v ∉ S, CentresDominated ((φ.D v).bind CMBaseChange.sg) (CMBaseChange.isobaricSegments B v) := by
  obtain ⟨l', ρ, z, hu, hT⟩ := C
  have hs : ∀ v ∉ S, (φ.D v + pads v A p).bind supp = ∑ i, supp (tw (nu _ (z i)) (AutomorphicTensorProduct.localComponentClass (ρ i) v)) := fun v hv => by
    obtain ⟨T, h⟩ := hT ⟨v, hv⟩
    rw [← paddedConverseDatum_local_eq_add]; exact members_supp Gl _ hb0 l' ρ z ⟨v, hv⟩ h
  obtain ⟨J, rk, hJ⟩ := pad_removal Gl Ex hb hL hR gA gAA l' ρ z hu hs
  have ps := lev_pos l'
  have tc : ∀ v i, AutomorphicTensorProduct.localComponentClass ((ρ i).twAbs (z i)) v = tw (nu _ (z i)) (AutomorphicTensorProduct.localComponentClass (ρ i) v) := fun v i =>
    (Gl k _ (ρ i) v (ps i)).2.2.2.2.2.2.1 (z i)
  refine ⟨J.val.map fun i => AutomorphicTensorProduct.cf ((ρ i).twAbs (z i)) (ps i), ?_, fun v hv => ⟨?_, fun un => ?_, fun un => ?_⟩, fun v hv => ?_⟩
  · rw [AutomorphicTensorProduct.rank, Multiset.map_map]; exact rk
  · rw [AutomorphicTensorProduct.isobaricSupport, Multiset.bind_map, (hJ v hv).1]
    exact Finset.sum_congr rfl fun i _ => congrArg supp (tc v i)
  · obtain ⟨T, h⟩ := hT ⟨v, hv⟩
    intro π hπ
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hπ
    have G : GoodPsi (ptV k v) (ψv v) := WeilDeligneTheory.F.psi_good _
    have U := (pk (paddedConverseDatum φ A p) ⟨v, hv⟩).unr G fun a ha => by
      rw [paddedConverseDatum_local_eq_add, Multiset.mem_add] at ha
      exact ha.elim (un a) fun ha => let ⟨j, _, e⟩ := Multiset.mem_map.1 ha; ⟨_, e.symm⟩
    have s := spherical_of_nonzero_whittaker_map (x := ptV k v) G _ _ U (pk (paddedConverseDatum φ A p) ⟨v, hv⟩).anti h i
    have s' := AutomorphicRepresentationsGL.Lc.sph_tw (x := ptV k v) ((AutomorphicRepresentationsGL.Red.sph_reidx (x := ptV k v) _).1 s) (z i)
    exact AutomorphicRepresentationsGL.Red.sph_iso (x := ptV k v) (LocalHarmonicAnalysis.LinkedSegments.iso_of_class_eq₂ (x := ptV k v) (AutomorphicRepresentationsGL.Lc.good_tw (Gl k _ (ρ i) v (ps i)).1 _)
      (Gl k _ ((ρ i).twAbs (z i)) v (ps i)).1 ((tc v i).trans (BaseChangeAndInduction.tw_nu (x := ptV k v) _ _)).symm) s'
  · obtain ⟨T, h⟩ := hT ⟨v, hv⟩
    have G : GoodPsi (ptV k v) (ψv v) := WeilDeligneTheory.F.psi_good _
    have gd := fun i => AutomorphicRepresentationsGL.Lc.good_reidx (l'.e i).toEquiv (Gl k _ (ρ i) v (ps i)).1
    have gn : ∀ i, 0 < dm (tw (nu _ (z i)) (AutomorphicTensorProduct.localComponentClass (ρ i) v)) ∧ IsGenericClass (ψv v) (tw (nu _ (z i)) (AutomorphicTensorProduct.localComponentClass (ρ i) v)) := fun i =>
      ⟨(dim_twist_localComponentClass Gl l' ρ z v i).symm ▸ ps i, (Gl k _ (ρ i) v (ps i)).2.2.2.2.1.tw (BaseChangeAndInduction.nu_cont _)⟩
    have irr := irr_members (x := ptV k v) G gd (member_cl l' ρ z v) gn fun i => by
      by_cases hi : i ∈ J
      · left; rw [← tc]
        exact AutomorphicTensorProduct.unitaryCuspSmallCentres_of_global Gl Ex k (AutomorphicTensorProduct.cf _ (ps i)) v (un _ (Multiset.mem_map_of_mem _ hi))
      · obtain ⟨j, hj, e⟩ := (hJ v hv).2 i hi
        rw [e]
        refine .inr ⟨BaseChangeAndInduction.cuspidal_charClass (BaseChangeAndInduction.nu_cont _), fun i' d hd ne => ?_⟩
        have := (pad_far hb hL gA gAA hv hj).2 d (by rw [hs v hv]; exact Multiset.mem_sum.2 ⟨i', Finset.mem_univ _, hd⟩) ne
        rw [exponent_character_nu_neg, sub_neg_eq_add]; linarith
    have := (pk (paddedConverseDatum φ A p) ⟨v, hv⟩).irrM G (by omega) gd (fun i => (member_cl l' ρ z v i).symm ▸ (gn i).2) irr h
    exact AutomorphicTensorProduct.irreducible_multiset_mono G ((paddedConverseDatum φ A p).gen v hv).1 this (by rw [paddedConverseDatum_local_eq_add]; exact Multiset.le_add_right _ _)
  · obtain ⟨T, hh⟩ := hT ⟨v, hv⟩
    have G : GoodPsi (ptV k v) (ψv v) := WeilDeligneTheory.F.psi_good _
    have gd := fun i => AutomorphicRepresentationsGL.Lc.good_tw (x := ptV k v) (AutomorphicRepresentationsGL.Lc.good_reidx (l'.e i).toEquiv (Gl k _ (ρ i) v (ps i)).1) (z i)
    have gn : ∀ i, 0 < dm (tw (nu _ (z i)) (AutomorphicTensorProduct.localComponentClass (ρ i) v)) ∧ IsGenericClass (ψv v) (tw (nu _ (z i)) (AutomorphicTensorProduct.localComponentClass (ρ i) v)) := fun i =>
      ⟨(dim_twist_localComponentClass Gl l' ρ z v i).symm ▸ ps i, (Gl k _ (ρ i) v (ps i)).2.2.2.2.1.tw (BaseChangeAndInduction.nu_cont _)⟩
    have d := pkg_dom h G (pk (paddedConverseDatum φ A p) ⟨v, hv⟩) gd (member_cl l' ρ z v) gn hh
    have e := members_split J (fun i => tw (nu _ (z i)) (AutomorphicTensorProduct.localComponentClass (ρ i) v)) (hs v hv) (pads_supp v A p) (hJ v hv).1
      fun i hi => by
        obtain ⟨j, -, e⟩ := (hJ v hv).2 i hi
        simp only [e]; exact LocalHarmonicAnalysis.LinkedSegments.Cu.supp (BaseChangeAndInduction.cuspidal_charClass (BaseChangeAndInduction.nu_cont _))
    have e' : CMBaseChange.isobaricSegments (J.val.map fun i => AutomorphicTensorProduct.cf ((ρ i).twAbs (z i)) (ps i)) v =
        (J.val.map fun i => tw (nu _ (z i)) (AutomorphicTensorProduct.localComponentClass (ρ i) v)).bind CMBaseChange.sg := by
      rw [CMBaseChange.isobaricSegments, AutomorphicTensorProduct.isobaricLocalClasses, Multiset.map_map]
      exact congrArg (fun M => Multiset.bind M CMBaseChange.sg) (Multiset.map_congr rfl fun i _ => tc v i)
    intro θ
    have d := d θ
    rw [paddedConverseDatum_local_eq_add, ← Fin.univ_val_map, e, Multiset.add_bind, Multiset.add_bind, hg_add, hg_add] at d
    rw [e']; linarith

theorem converse_with_dominance_of_converse (h : LocDom) (Cv : AutomorphicTensorProduct.Conv) (Gl : Glob) (Ex : LocalExponentBounds) (PN : PadNice) (EF : EpsFin) : ConvD := by
  intro k _ _ m n T b x₀ hU h1 hnm hp
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hnm
  set L : ℝ := ((n + p : ℕ) : ℝ) / 2 + 2
  have L2 : 2 ≤ L := by have : (0 : ℝ) ≤ ((n + p : ℕ) : ℝ) / 2 := by positivity
                        simp only [L]; linarith
  set c : ℝ := |b| + L + 1
  have c0 : L < c := by have := abs_nonneg b; simp only [c]; linarith
  let A : ℕ → ℝ := fun j => c * (j + 1)
  have Ac : ∀ j, c ≤ A j := fun j => le_mul_of_one_le_right (by linarith) (by have := Nat.cast_nonneg (α := ℝ) j; linarith)
  have A0 : ∀ j, 0 ≤ A j := fun j => by have := Ac j; linarith
  set X : ℝ := ∑ j ∈ Finset.range p, (A j + 2)
  have X0 : 0 ≤ X := Finset.sum_nonneg fun j _ => by linarith [A0 j]
  have hb := abs_nonneg b
  have hx := abs_nonneg x₀
  obtain ⟨κ0, hκ⟩ := Cv k (n + p) T (|b| + |x₀| + X) hU (by omega) hp (by linarith)
  refine ⟨κ0, fun l hl φ bd nice => ?_⟩
  have bd' : (paddedConverseDatum φ A p).Bd (|b| + |x₀| + X) := paddedConverseDatum_exponent_bound bd A p (by linarith [le_abs_self b]) fun j hj => by
    have : A j + 2 ≤ X := Finset.single_le_sum (f := fun j => A j + 2) (fun j _ => by linarith [A0 j]) (Finset.mem_range.2 hj)
    rw [abs_of_nonneg (A0 j)]; linarith
  refine concl_dom h Gl Ex h1 bd L2 (by simp only [L]; linarith) (fun j _ => ?_) (fun j _ j' _ ne => ?_) (abs_segmentCentre_le bd')
    (hκ l hl _ (nice_of Gl _ (by linarith) _ (nice_paddedConverseDatum EF PN hU (by omega) hp nice A A0 p)))
  · have := Ac j; have := le_abs_self b; simp only [c] at *; linarith
  · have e : A j - A j' = c * ((j - j' : ℤ) : ℝ) := by simp only [A]; push_cast; ring
    have : (1 : ℝ) ≤ |((j - j' : ℤ) : ℝ)| := by
      have h : (1 : ℤ) ≤ |(j : ℤ) - j'| := Int.one_le_abs (by omega)
      rw [← Int.cast_abs]; exact_mod_cast h
    rw [e, abs_mul, abs_of_pos (by linarith)]
    exact c0.trans_le (le_mul_of_one_le_right (by linarith) this)
end CyclicBaseChange.ConverseTheoremDominance
