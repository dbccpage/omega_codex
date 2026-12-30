import Gln.ArtinConjecture.GaloisFields.LFunctions.TwistedNonvanishing.Statements
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open NumberField Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.oftenTrue
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW
open LocalCorrespondence (lf)

variable {k : Fld} [NumberField k] [IsCMField k]

def DeepPlaceNormProduct (Tw : Tower2 k) : ℝ := ∏ w ∈ Tw.Sd, RamanujanSelberg.q w

omit [IsCMField k] in
theorem q_gt (w : RamanujanSelberg.Pl k) : 1 < RamanujanSelberg.q w :=
  Nat.one_lt_cast.2 (NumberField.HeightOneSpectrum.one_lt_absNorm w)

theorem one_lt_Qd (Tw : Tower2 k) : 1 < DeepPlaceNormProduct Tw := by
  obtain ⟨w, hw⟩ := Tw.ne
  unfold DeepPlaceNormProduct
  rw [← Finset.mul_prod_erase _ _ hw]
  have h1 : 1 ≤ ∏ x ∈ Tw.Sd.erase w, RamanujanSelberg.q x := Finset.one_le_prod₀ fun x _ => (q_gt x).le
  nlinarith [q_gt w]

theorem T_eq (Tw : Tower2 k) (e : ℕ) : Tw.T e = DeepPlaceNormProduct Tw ^ e := by
  show ∏ w ∈ Tw.Sd, RamanujanSelberg.q w ^ e = _
  rw [Finset.prod_pow]
  rfl

theorem sameFam_self (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) (Tw : Tower2 k) {e : ℕ} {t : Tw.Dat} (ht : t ∈ Tw.Floor e) :
    SameFam Tw e t t := by
  obtain ⟨a, ε, r, h⟩ := hT.llc.2.2.1
  obtain ⟨f, hf⟩ := ht
  choose ω hω using f.cusp.cen
  have hc := (hT.compF a ε r h k f hf.1.2.2.1).1
  refine ⟨f, f, hf.1.1, hf.1.1, hf, hf, ⟨ω, hω, hω⟩, fun w _ => ?_⟩
  obtain ⟨⟨σ, hσ, -⟩, hu⟩ := hc w
  refine ⟨σ, σ, hσ, hσ, ?_⟩
  have c : ∀ {m : ℕ} (e : f.n = m), LocalCorrespondence.Irr.Iso (e ▸ σ : LocalCorrespondence.Irr (lf w) m) (e ▸ σ : LocalCorrespondence.Irr (lf w) m) := fun e => by
    subst e; exact hu σ σ hσ hσ
  exact c hf.1.1

def famOf (Tw : Tower2 k) (e : ℕ) (t₀ : Tw.Dat) (h₀ : t₀ ∈ Tw.Floor e) (t : Tw.Dat) : Fam Tw :=
  ⟨e, if h : t ∈ Tw.Floor e then ⟨{t' ∈ Tw.Floor e | SameFam Tw e t t'}, t, h, rfl⟩
  else ⟨{t' ∈ Tw.Floor e | SameFam Tw e t₀ t'}, t₀, h₀, rfl⟩⟩

theorem famOf_fst (Tw : Tower2 k) (e : ℕ) (t₀ : Tw.Dat) (h₀ : t₀ ∈ Tw.Floor e) (t : Tw.Dat) :
    (famOf Tw e t₀ h₀ t).1 = e := rfl

theorem mem_famOf (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) (Tw : Tower2 k) (e : ℕ) (t₀ : Tw.Dat) (h₀ : t₀ ∈ Tw.Floor e) {t : Tw.Dat}
    (h : t ∈ Tw.Floor e) : t ∈ (famOf Tw e t₀ h₀ t).2.1 := by
  simp only [famOf, dif_pos h]
  exact ⟨h, sameFam_self hT Tw h⟩

theorem fam_sub (Tw : Tower2 k) (i : Fam Tw) : i.2.1 ⊆ Tw.Floor i.1 := by
  obtain ⟨t, -, hF⟩ := i.2.2
  intro x hx
  rw [hF] at hx
  exact hx.1

theorem pigeon (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) (Tw : Tower2 k) (e : ℕ) (P : Tw.Dat → Prop) (hfin : (Tw.Floor e).Finite)
    (B : ℝ) (hfam : {i : Fam Tw | i.1 = e}.Finite) (hB : ({i : Fam Tw | i.1 = e}.ncard : ℝ) ≤ B)
    (hG : 0 < {t ∈ Tw.Floor e | P t}.ncard) :
    ∃ i : Fam Tw, i.1 = e ∧ ({t ∈ Tw.Floor e | P t}.ncard : ℝ) ≤ B * {t ∈ i.2.1 | P t}.ncard := by
  have hGf : {t ∈ Tw.Floor e | P t}.Finite := hfin.subset fun t ht => ht.1
  obtain ⟨t₀, ht₀⟩ := Set.nonempty_of_ncard_ne_zero hG.ne'
  have hmap : ∀ a ∈ hGf.toFinset, famOf Tw e t₀ ht₀.1 a ∈ hfam.toFinset := fun a _ => by
    rw [Set.Finite.mem_toFinset]; exact famOf_fst Tw e t₀ ht₀.1 a
  have hne : hfam.toFinset.Nonempty := ⟨_, hmap t₀ ((Set.Finite.mem_toFinset _).2 ht₀)⟩
  have hpos : (0 : ℝ) < hfam.toFinset.card := by exact_mod_cast hne.card_pos
  obtain ⟨y, hy, hb⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmap hne
    (b := (hGf.toFinset.card : ℝ) / hfam.toFinset.card) (by rw [nsmul_eq_mul, mul_div_cancel₀ _ hpos.ne'])
  have hye : y.1 = e := (Set.Finite.mem_toFinset hfam).1 hy
  refine ⟨y, hye, ?_⟩
  have hsub : ((hGf.toFinset.filter fun x => famOf Tw e t₀ ht₀.1 x = y : Finset Tw.Dat) : Set Tw.Dat) ⊆
      {t ∈ y.2.1 | P t} := by
    intro x hx
    simp only [Finset.coe_filter, Set.Finite.mem_toFinset] at hx
    obtain ⟨⟨hxF, hxP⟩, hxy⟩ := hx
    refine ⟨?_, hxP⟩
    subst hxy
    exact mem_famOf hT Tw e t₀ ht₀.1 hxF
  have hfin2 : {t ∈ y.2.1 | P t}.Finite := hfin.subset fun t ht => hye ▸ fam_sub Tw y ht.1
  have h1 : ((hGf.toFinset.filter fun x => famOf Tw e t₀ ht₀.1 x = y).card : ℝ) ≤ {t ∈ y.2.1 | P t}.ncard := by
    rw [← Set.ncard_coe_finset]; exact_mod_cast Set.ncard_le_ncard hsub hfin2
  rw [Set.ncard_eq_toFinset_card _ hfam] at hB
  rw [Set.ncard_eq_toFinset_card _ hGf]
  have hq : (0 : ℝ) ≤ (hGf.toFinset.card : ℝ) / hfam.toFinset.card := by positivity
  calc (hGf.toFinset.card : ℝ) = hfam.toFinset.card * ((hGf.toFinset.card : ℝ) / hfam.toFinset.card) := by
        rw [mul_div_cancel₀ _ hpos.ne']
    _ ≤ B * {t ∈ y.2.1 | P t}.ncard := mul_le_mul hB (hb.trans h1) hq (hpos.le.trans hB)

theorem sum_ge (Tw : Tower2 k) (i : Fam Tw) (hi : i.2.1.Finite) (P : Tw.Dat → Prop) (mass : Mem Tw i → ℝ) (m : ℝ)
    (hm0 : 0 ≤ m) (hm : ∀ τ, m ≤ mass τ) [Fintype (Mem Tw i)] :
    ({t ∈ i.2.1 | P t}.ncard : ℝ) * m ≤ ∑ τ : Mem Tw i, if P τ.1 then mass τ else 0 := by
  have hsub : {t ∈ i.2.1 | P t} ⊆ (fun τ : Mem Tw i => τ.1) '' {τ | P τ.1} := by
    rintro t ⟨ht, hP⟩; exact ⟨⟨t, ht, hi⟩, hP, rfl⟩
  have h1 : ({t ∈ i.2.1 | P t}.ncard : ℝ) ≤ (Finset.univ.filter fun τ : Mem Tw i => P τ.1).card := by
    have h2 := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))
    rw [show {τ : Mem Tw i | P τ.1} = ((Finset.univ.filter fun τ : Mem Tw i => P τ.1 : Finset _) : Set _) by
      ext; simp, Set.ncard_coe_finset] at h2
    exact_mod_cast h2
  calc _ ≤ ((Finset.univ.filter fun τ : Mem Tw i => P τ.1).card : ℝ) * m := mul_le_mul_of_nonneg_right h1 hm0
    _ = ∑ τ : Mem Tw i, if P τ.1 then m else 0 := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum fun τ _ => by split_ifs; exacts [hm τ, le_rfl]

end ArtinGaloisProofs.oftenTrue
