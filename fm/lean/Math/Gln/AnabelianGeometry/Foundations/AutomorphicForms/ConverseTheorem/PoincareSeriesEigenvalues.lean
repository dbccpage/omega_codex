import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ConverseTheorem.CentralInvariance
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Unfolding.Main
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.Cv.PoincareSeriesEigenforms
open B2 WhittakerUnfolding GoodLocalData
variable {ka K Om : Type} [Field ka] [Field K] [Algebra ka K] [Field Om] {k : ℕ} {F : AdditiveCharacterFrame ka K Om}
def PoincareSeriesTerm (s : GL (Fin (k + 2)) K) (Wh : Fam ka K (k + 2) → Om) (κ : Fam ka K (k + 1) → Om) (g : Fam ka K (k + 2)) (h : Fam ka K (k + 1)) : Om :=
  Wh (fun V => s * up (h V) * g V) * κ h
theorem psN_off_mul_psN_on {j : ℕ} {n : Fam ka K (k + 1)} {n' : Fam ka K (j + 1)} (e : ∀ V, Lo.sd (n' V) = Lo.sd (n V)) : psN F.om F.ψ (off F n') * psN F.om F.ψ (on F n) = psN F.om F.ψ n := by
  rw [psN, psN, ← AddChar.map_add_eq_mul, ← map_add, psN]
  congr 2; funext V
  change Lo.sd (off F _ V) + Lo.sd (on F _ V) = Lo.sd (n V)
  simp only [off, on]
  split_ifs <;> simp [sd_one, e]
theorem enf (kf : CuspFormHypothesesConjunction) (kl : LocalAlgebraFacts) (hF : F.IsAdmissibleAdditiveCharacterFrame) : ConverseTheoremTwists.EnF F := by
  obtain ⟨-, -, -, -, g0, g1, -, -, -, dv, fs, fo, wu, -, -, -, sw, ln, -, tw, -, -, -, -, -, -, -, cj, e1, e2, ue, th, r0, r3, -⟩ := kf
  obtain ⟨iw, zm, pi, -, -, ch, -, -, -, se, -⟩ := kl
  exact ⟨⟨g0, g1, dv, fs, fo, wu, sw, ln, tw, cj, e1, e2, ue, th, r0, r3, iw, zm, pi, ch, se⟩, fr_neg hF, hF.2.1, hF.2.2.2.2.2.2.2.1⟩
variable (kf : CuspFormHypothesesConjunction) (kl : LocalAlgebraFacts) (hF : F.IsAdmissibleAdditiveCharacterFrame) {w : Sat ka K Om} {Wh : Fam ka K (k + 2) → Om} {t κ} (hW : Sph F w Wh) (hκ : Kap F t κ) {s : GL (Fin (k + 2)) K} (hs : s = 1 ∨ s = cy (k + 2) K)
include kf kl hF
theorem pt_ad (s : GL (Fin (k + 2)) K) {g : Fam ka K (k + 2)} {h : Fam ka K (k + 1)} (hg : IsAdelicFamily g) (hh : IsAdelicFamily h) : IsAdelicFamily fun V => s * up (h V) * g V :=
  ad_mul (ad_mul ((enf kf kl hF).cst s) (ConverseTheoremTwists.ad_up hh)) hg
include hW hκ hs
theorem pt_N {g n h} (hg : IsAdelicFamily g) (hn : Up n) (hh : IsAdelicFamily h) : PoincareSeriesTerm s Wh κ g (n * h) = psN F.om F.ψ n * PoincareSeriesTerm s Wh κ g h := by
  have E := enf kf kl hF
  have e1 : (fun V => s * up ((n * h) V) * g V) = (fun V => s * up (n V) * s⁻¹) * fun V => s * up (h V) * g V := by
    funext V; simp only [Pi.mul_apply, mul_assoc, ConverseTheoremTwists.up_hom, inv_mul_cancel_left]
  rw [PoincareSeriesTerm, PoincareSeriesTerm, e1, hW.2.1 (fun V => s * up (n V) * s⁻¹) _ ⟨pt_ad kf kl hF s (E.cst s⁻¹) hn.1, fun V => (ConverseTheoremTwists.up_conj_s hs (hn.2 V)).1⟩ (pt_ad kf kl hF s hg hh), hκ.2.1 _ _ hn,
    ← psN_off_mul_psN_on (n' := fun V => s * up (n V) * s⁻¹) fun V => (ConverseTheoremTwists.up_conj_s hs (hn.2 V)).2]
  ring
omit hs in
theorem pt_K {g} (hg : IsAdelicFamily g) : ∃ N, 0 ≤ N ∧ ∀ h u, IsAdelicFamily h → IsInPrincipalCongruenceLevel N u → PoincareSeriesTerm s Wh κ g (h * u) = PoincareSeriesTerm s Wh κ g h := by
  have E := enf kf kl hF
  obtain ⟨N, n1, -, n3⟩ := (((E.p.g0 ka K Om _ _ _ _ (k + 2) E.fr).2.2 0 le_rfl).2.2.1 g hg).2
  have h2 : (0 : B.HDiv ka K) ≤ Finsupp.single F.v 2 := by simp
  refine ⟨N + Finsupp.single F.v 2, add_nonneg n1 h2, fun h u hh hu => ?_⟩
  obtain ⟨a, b⟩ := ConverseTheoremTwists.iwahori_and_char_ell_eq_one_of_congruence (E.un _) (frame_v hF E.p.g1) (by simpa using n1 F.v) (hu F.v)
  rw [PoincareSeriesTerm, PoincareSeriesTerm, hκ.2.2.2.1 _ _ (fun z _ => (hu z).1) a, show F.ps F.v (_ + _) = 1 from b, one_mul,
    ← hW.2.2.1 _ _ (pt_ad kf kl hF s hg hh) (n3 (fun V => up (u V)) fun V => ConverseTheoremTwists.up_cong (HeckeRootBoundMain.cong_mono (E.un V) (le_add_of_nonneg_right h2 V) (hu V)))]
  congr 2; funext V
  simp [ConverseTheoremTwists.up_hom, mul_assoc]
theorem pt_T {g} (hg : IsAdelicFamily g) (d) : {a | hd a (k + 1) = d ∧ ∃ h, IsInPrincipalCongruenceLevel 0 h ∧ PoincareSeriesTerm s Wh κ g (tp F.pi a * h) ≠ 0}.Finite := by
  obtain ⟨E, hE⟩ := supp kf hF hW hg
  choose n b u hu hn e using fun V => (kl.1 K V.1 (F.pi V) Om _ (k + 1) (frame hF (kG1 kf) V).2.choose_spec.1 (t V)).1
  let C : B.HDiv ka K := Finsupp.onFinset (F.T ∪ E.support) (fun V => if V ∈ F.T then ∑ i, |b V i| else (k + 1 : ℕ) * |E V|) fun V h => by
    by_contra c; simp at c; simp [c] at h
  refine (fin_div hF C d).subset fun a ⟨h1, h, hh, h0⟩ => ⟨h1, ?_⟩
  have hT : ∀ V ∈ F.T, ∀ i, |a i V| ≤ C V := fun V hV i => by
    obtain ⟨n', u', p, q, r, e'⟩ := hκ.2.2.2.2 _ (right_ne_zero_of_mul h0)
    have e2 := congrFun e' V
    simp only [on, if_pos hV, Pi.mul_apply, tp] at e2
    have uK : u' V ∈ Kx _ V := by
      rcases Finset.mem_insert.1 hV with rfl | c
      exacts [mem_Kg_of_iwahori (unV hF _) r, q V c]
    have := (unV hF V).torus (a := fun i => a i V) (b := b V) (up_mul (p.2 V) (hn V)) (mul_mem (mul_mem (hu V) uK) (inv_mem (hh V).1)) (by
      rw [eq_mul_inv_of_mul_eq e2, e V]; group)
    simp only [C, Finsupp.onFinset_apply, if_pos hV, ← this]
    exact Finset.single_le_sum (f := fun i => |a i V|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have hO := fun V hV a' e => hE V hV (fun V => s * up ((tp F.pi a * h) V)) a' (s * up (h V))
    (mul_mem (by rcases hs with rfl | rfl; exacts [one_mem _, cyclicPermMatrix_mem_maximalCompact matrix_identities_hold]) (ConverseTheoremTwists.up_K (hh V).1))
    (ad_mul ((enf kf kl hF).cst s) (ConverseTheoremTwists.ad_up (ad_mul (isAdelicFamily_tp_of_units _ _) (ad_K fun V => (hh V).1)))) e (left_ne_zero_of_mul h0)
  refine hs.imp (fun c i V => ?_) fun c i V => ?_ <;> by_cases hV : V ∈ F.T
  · exact (abs_le.1 (hT V hV i)).1
  · have := chain (hO V hV (Fin.snoc (fun i => a i V) 0) (by simp [c, ConverseTheoremTwists.up_hom, tp, upperBlockEmbedding_diagonalPow matrix_identities_hold])) (Fin.le_last i.castSucc)
    simp only [C, Finsupp.neg_apply, Finsupp.onFinset_apply, if_neg hV]
    simp only [Fin.snoc_last, Fin.snoc_castSucc] at this; omega
  · exact (abs_le.1 (hT V hV i)).2
  · have := chain (hO V hV (Fin.cons 0 fun i => a i V) (by simp [c, ConverseTheoremTwists.up_hom, tp, ← lowerBlockEmbedding_diagonalPow matrix_identities_hold, dn, mul_assoc])) (Fin.zero_le i.succ)
    simp only [C, Finsupp.onFinset_apply, if_neg hV]
    simp only [Fin.cons_zero, Fin.cons_succ] at this; omega
theorem pt_fin {g h} (hg : IsAdelicFamily g) (hh : IsAdelicFamily h) : {c : GL (Fin (k + 1)) K ⧸ UpperUnitriangularSubgroup₂ (k + 1) K | PoincareSeriesTerm s Wh κ g (cst (Quotient.out c)⁻¹ * h) ≠ 0}.Finite := by
  have := hF.1.2.2.1
  obtain ⟨N, hN, pk⟩ := pt_K (s := s) kf kl hF hW hκ hg
  obtain ⟨ga, gc, gN⟩ := kf.2.2.2.2.1 ka K Om _ _ _ _ (k + 1) hF.1
  obtain ⟨d, hd, -⟩ := (ga h h hh hh).2.1
  obtain ⟨_, -, vo⟩ := kf.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ka K Om _ _ _ _ k hF.1
  have fs := (vo F.pi N d (fun h => if PoincareSeriesTerm s Wh κ g h = 0 then 0 else 1) hF.2.1 ⟨hN, fun y hy γ hγ u hu => by
      rw [Subgroup.mem_bot.1 hγ, show (cst 1 : Fam ka K (k + 1)) = 1 from rfl, one_mul]; simp only [pk y u hy hu]⟩
    fun n y hn hy => by simp only [pt_N kf kl hF hW hκ hs hg hn hy, mul_eq_zero, psN, (F.ψ.val_isUnit _).ne_zero, false_or]).1.2
    (by simpa using pt_T kf kl hF hW hκ hs hg d)
  have := ((kf.2.1 _ Om (cG ka ⊤) (AdelicCongruenceSubgroup (k + 1) N) (cG ka (UpperUnitriangularSubgroup₂ (k + 1) K)) (Subgroup.closure_mono (Set.image_mono (Set.subset_univ _))) _ fs.1
    fun g hg => ((gN N hN).2.2.1 g (ite_ne_right_iff.1 hg).1.1).1).1.1 fs).2 h
  obtain ⟨e, he⟩ := exists_coset_equiv_out_inv_eq F.v (UpperUnitriangularSubgroup₂ (k + 1) K)
  refine (this.preimage e.injective.injOn).subset fun c hc => ?_
  obtain ⟨δ, hδ, q⟩ := he c
  have a := fs.1 (cst (Quotient.out c)⁻¹ * h) δ hδ 1 (one_mem _)
  change _ ≠ _
  rw [q, mul_assoc, ← mul_one (δ * _), a, cut, if_pos ⟨ad_mul (gc _).1 hh, by simpa using deg_mul (gc _).2 hd⟩, if_neg hc]
  exact one_ne_zero
theorem poincareSeries_eigAt {V} (hV : V ∉ F.T) {h} (hh : IsAdelicFamily h) : EigAt F.sq (fun g => WhittakerCosetSum s Wh κ g h) V (w V) := by
  have E := enf kf kl hF
  refine ⟨(hW.2.2.2.1 V hV).1, fun n π hπ g hg => ?_⟩
  have e := fun (f : GL (Fin (k + 2)) K ⧸ Kx _ V → Om) => finsum_mem_eq_finite_toFinset_sum f (ConverseTheoremTwists.finite_quotient_of_length E V n)
  rw [unif_eq hπ (E.un V)]
  refine (e _).trans ?_
  unfold WhittakerCosetSum
  rw [mul_finsum]
  refine (finsum_sum_comm _ _ fun (c : GL (Fin (k + 2)) K ⧸ Kx _ V) _ => pt_fin kf kl hF hW hκ hs (ad_mul hg (ad_single V c.out)) hh).symm.trans (finsum_congr fun c => ?_)
  unfold PoincareSeriesTerm
  rw [← Finset.sum_mul, ← mul_assoc]
  congr 1
  refine Eq.trans ?_ ((hW.2.2.2.1 V hV).2 n _ (E.un V) _ (pt_ad kf kl hF s hg (ad_mul (E.cst c.out⁻¹) hh)))
  refine Eq.trans (Finset.sum_congr rfl fun c' _ => congrArg Wh (funext fun W => (mul_assoc _ _ _).symm)) (e _).symm
end PadicSections.G.FunctionFieldLanglands.Cv.PoincareSeriesEigenforms
