import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.Propositions
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CharacterInduction.RankOneForms
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.AutomorphicInductionCharacters
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.InducedConverseTheorem ArtinGalois.BaseChangeIntermediate
variable {F : Type} [Field F] [NumberField F]

theorem pair_sub_self (hI : IsSemidefiniteInnerProduct) {a b : Dat F} {x y z : ℂ} (ha : G a) (hb : G b) (h1 : Pair a a x) (h2 : Pair a b y)
    (h3 : Pair b b z) : Pair (a - b) (a - b) (ip (a - b) (a - b)) := by
  have e : a - b = a + (-1 : ℂ) • b := by
    funext v m; simp [sub_eq_add_neg]
  have hc : Conv (a + (-1 : ℂ) • b) := e ▸ (g_sub hI ha hb).1.1
  have ka := pair_comb _ hc h1 (pair_symm h2)
  have kb := pair_comb _ hc h2 h3
  have k := pair_comb _ hc (pair_symm ka) (pair_symm kb)
  rw [← e] at k
  rw [ip_eq_of_pair hI k]
  exact k

theorem pair_sum (hI : IsSemidefiniteInnerProduct) {ι : Type} (s : Finset ι) (f : ι → Dat F) {c : Dat F} (hc : G c)
    (hg : ∀ i ∈ s, G (f i)) (h : ∀ i ∈ s, ∃ x, Pair (f i) c x) : ∃ x, Pair (∑ i ∈ s, f i) c x := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_⟩
    rw [Finset.sum_empty]
    exact ⟨(g_zero hI hc).1.1, hc.1.1, by simp [Z, term]⟩
  | insert i s hi ih =>
    obtain ⟨x, hx⟩ := ih (fun j hj => hg j (Finset.mem_insert_of_mem hj)) fun j hj => h j (Finset.mem_insert_of_mem hj)
    obtain ⟨y, hy⟩ := h i (Finset.mem_insert_self i s)
    refine ⟨y + 1 * x, ?_⟩
    have := pair_comb (1 : ℂ) (by
      rw [one_smul, ← Finset.sum_insert hi]; exact (g_sum hI _ f hc hg).1.1) hy hx
    rwa [one_smul, ← Finset.sum_insert hi] at this

theorem pair_sum_self (hI : IsSemidefiniteInnerProduct) (hO : Orth) (hL : LuoRudnickSarnakExponentBound) {S : RamanujanSelberg.RealIsobaricSum F} (hS : IsSum S) {a : Dat F} (ha : G a)
    (h : ∀ π : RamanujanSelberg.Form F, Sph π.φ → ∃ y, Pair a (cuspFormDatum π) y) :
    (∃ y, Pair a (isobaricSumDatum S) y) ∧ ∃ z, Pair (isobaricSumDatum S) (isobaricSumDatum S) z := by
  have hg : ∀ i ∈ Finset.univ, G (cuspFormDatum (S.f i)) := fun i _ => form_g hI hO hL _ (hS.2 i)
  rw [datS_eq_sum_datF hS.1]
  constructor
  · obtain ⟨y, hy⟩ := pair_sum hI _ _ ha hg fun i _ => by
      obtain ⟨w, hw⟩ := h _ (hS.2 i)
      exact ⟨_, pair_symm hw⟩
    exact ⟨_, pair_symm hy⟩
  · refine pair_sum hI _ _ (g_sum hI _ _ ha hg) hg fun j hj => ?_
    obtain ⟨w, hw⟩ := pair_sum hI Finset.univ (fun i => cuspFormDatum (S.f i)) (hg j hj) hg
      fun i _ => ⟨_, (hO F _ _ (hS.2 i) (hS.2 j)).2⟩
    exact ⟨_, pair_symm hw⟩

end ArtinGaloisProofs.AutomorphicInductionCharacters

open ArtinGaloisProofs.AutomorphicInductionCharacters ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.InducedConverseTheorem ArtinGalois.BaseChangeIntermediate ArtinGalois.InducedDatumApproximation in
theorem ArtinGalois.EN.nCharInd_holds : ArtinGalois.EN.NCharInd := by
  intro hM hB hC k K _ _ _ _ _ hTP hPP χ hχ
  have hI := hB.ip
  have hO := hM.orth
  have hL := hM.lrs
  have hk := hB.hk
  obtain ⟨o, ho, ho1⟩ := (hB.tw K).2.2
  obtain ⟨η, hη, hcl⟩ := hC k K
  obtain ⟨i₁, hn1, hr⟩ := hcl χ o hχ ho
  obtain ⟨i₂, hn2, -⟩ := hcl o o ho ho
  have one : ∀ θ : RamanujanSelberg.Form K, FinChar θ → ∀ i, Pair (ind k (cuspFormDatum θ * cuspFormDatum (η i))) (ind k (cuspFormDatum θ * cuspFormDatum (η i))) 1 →
      ∃ π : RamanujanSelberg.Form k, Sph π.φ ∧ π.IsTemperedAtAlmostAllPlaces ∧ EqAtAlmostAllPlaces (ind k (cuspFormDatum θ * cuspFormDatum (η i))) (cuspFormDatum π) := by
    intro θ hθ i h1
    obtain ⟨g, hg, hgn, hge⟩ := (hB.tw K).1 θ (η i) hθ.2.1 (hη i).1.2.1 (hη i).1.1
    have hgn' : g.n = 1 := hgn.trans hθ.1
    obtain ⟨⟨⟨n₀, hA⟩, -⟩, h111, π, n, hπ, hn, hp⟩ := hPP g hg
    have hbA : HasPositiveBound (ind k (cuspFormDatum g)) := hb_ind_of_bounded zero_le_one (char_le hk g hgn')
    have hGA := g_pair hI hA hbA
    have hbA' : HasPositiveBound (ind k (cuspFormDatum θ * cuspFormDatum (η i))) := hb_ind_of_bounded zero_le_one fun w m => (char_mul hk θ (η i) hθ.1 (hη i).1.1 w m).1
    have hGA' := g_pair hI h1 hbA'
    have hae : EqAtAlmostAllPlaces (ind k (cuspFormDatum θ * cuspFormDatum (η i))) (ind k (cuspFormDatum g)) := ind_ae (ae_symm hge)
    have e1 : ip (ind k (cuspFormDatum g)) (ind k (cuspFormDatum g)) = 1 := by
      rw [ip_congr_ae_left hI hGA' hbA hae (g_ae hI hGA' hbA hae), ip_congr_ae_right hI hGA' hbA hae hGA', ip_eq_of_pair hI h1]
    have hGπ := form_g hI hO hL π hπ
    have e2 : ip (ind k (cuspFormDatum g)) (cuspFormDatum π) = (n : ℂ) := ip_eq_of_pair hI hp
    have e3 : ip (cuspFormDatum π) (cuspFormDatum π) = 1 := by rw [ip_datF_datF_eq_ite_near hI hO π π hπ hπ, if_pos (near_refl π)]
    have ev : ip (ind k (cuspFormDatum g) - cuspFormDatum π) (ind k (cuspFormDatum g) - cuspFormDatum π) = 2 - 2 * (n : ℂ) := by
      rw [ip_sub_left₂ hI hGA hGπ (g_sub hI hGA hGπ), ip_sub_right₂ hI hGA hGA hGπ, ip_sub_right₂ hI hGπ hGA hGπ,
        ip_conj_symm hI hGA hGπ, e1, e2, e3, star_intCast]
      ring
    have hnn := innerProduct_self_re_nonneg hI (g_sub hI hGA hGπ)
    rw [ev] at hnn
    simp at hnn
    have : n = 1 := le_antisymm (by exact_mod_cast (by linarith : (n : ℝ) ≤ 1)) hn
    subst this
    have hd := pair_sub_self hI hGA hGπ hA hp (hO k π π hπ hπ).2
    rw [show ip (ind k (cuspFormDatum g) - cuspFormDatum π) (ind k (cuspFormDatum g) - cuspFormDatum π) = 0 by rw [ev]; norm_num] at hd
    let S : RamanujanSelberg.RealIsobaricSum k := ⟨1, fun _ => π, fun _ => 0⟩
    have hS : IsSum S := ⟨fun _ => rfl, fun _ => hπ⟩
    have e : isobaricSumDatum S = cuspFormDatum π := by rw [ArtinGaloisProofs.AutomorphicInductionCharacters.datS_eq_sum_datF hS.1]; simp [S]
    have hAπ := h111 S hS (by rw [e]; exact hd)
    rw [e] at hAπ
    exact ⟨π, hπ, temperedAE_of_ae_ind_character hk hB.dict g hg hgn' π hπ hAπ, ae_trans hae hAπ⟩
  obtain ⟨⟨⟨n₀, hA⟩, hints⟩, h111, -⟩ := hPP χ hχ.2.1
  set a := ind k (cuspFormDatum χ) with ha'
  have hba : HasPositiveBound a := hb_ind_of_bounded zero_le_one (char_le hk χ hχ.1)
  have hGa := g_pair hI hA hba
  let D : ℝ := Module.finrank k K
  let r : ℕ → Dat k := fun i => ind k (cuspFormDatum χ * cuspFormDatum (η i)) * star (ind k (cuspFormDatum o * cuspFormDatum (η i))) - ind k (cuspFormDatum χ * star (cuspFormDatum o))
  have hrb : ∀ i, HasPositiveBound (r i) := fun i => ⟨1 / 2, by norm_num, bd_of_le (C := D * D + D) fun v m _ => by
    have l : ∀ b : Dat K, (∀ w m, ‖b w m‖ ≤ 1) → ‖ind k b v m‖ ≤ D := fun b hb =>
      (ind_le zero_le_one hb v m).trans (one_mul _).le
    simp only [r, Pi.sub_apply, Pi.mul_apply, Pi.star_apply]
    refine (norm_sub_le _ _).trans (add_le_add ?_ (l _ fun w m => (char_mul hk χ o hχ.1 ho.1 w m).2))
    rw [norm_mul, norm_star]
    exact mul_le_mul (l _ fun w m => (char_mul hk χ (η i) hχ.1 (hη i).1.1 w m).1)
      (l _ fun w m => (char_mul hk o (η i) ho.1 (hη i).1.1 w m).1) (norm_nonneg _) (Nat.cast_nonneg _)⟩
  let i₀ := max i₁ i₂
  have hrp := hr r fun _ => rfl
  have hrG : ∀ i ≥ i₀, G (r i) := fun i hi => by
    obtain ⟨n, hn, -⟩ := hrp i ((le_max_left _ _).trans hi) i ((le_max_left _ _).trans hi)
    exact g_pair hI hn (hrb i)
  have hprod : ∀ i ≥ i₀, ∃ S, IsSum S ∧ EqAtAlmostAllPlaces (r i) (isobaricSumDatum S - a) := by
    intro i hi
    obtain ⟨π, hπ, hπt, hπe⟩ := one χ hχ i (hn1 i ((le_max_left _ _).trans hi))
    obtain ⟨π', hπ', -, hπe'⟩ := one o ho i (hn2 i ((le_max_right _ _).trans hi))
    obtain ⟨σ, hσ, -, hσe⟩ := (hB.tw k).2.1 π' hπ'
    obtain ⟨S, hS, hSe, hSu⟩ := hTP π σ hπ hσ
    refine ⟨S, ⟨hSu (Or.inl hπt), hS⟩, ae_sub ?_ (ind_ae ?_)⟩
    · exact ae_trans (ae_trans (ae_mul hπe (ae_star hπe')) (ae_mul (ae_refl _) (ae_symm hσe))) (ae_symm hSe)
    · refine ho1.mono fun w hw m hm => ?_
      simp [hw m hm]
  have hw : ∀ y : Dat k, G y → ∀ ε : ℝ, 0 < ε → ∃ S, IsSum S ∧ ‖ip (isobaricSumDatum S) y - ip a y‖ < ε := by
    intro y hy ε hε
    obtain ⟨i, hi, hlt⟩ := weak_small hI r i₀ (D ^ 4 + 1) (by positivity) hrG (fun i hi j hj => by
      obtain ⟨n, hn, hle, hne⟩ := hrp i ((le_max_left _ _).trans hi) j ((le_max_left _ _).trans hj)
      refine ⟨n, ip_eq_of_pair hI hn, ?_, hne⟩
      have : (n : ℝ) ≤ D ^ 4 := by simp only [D]; exact_mod_cast hle
      linarith) hy hε
    obtain ⟨S, hS, he⟩ := hprod i hi
    have hSg := sum_g hI hO hL hGa hS
    refine ⟨S, hS, ?_⟩
    rwa [← ip_sub_left₂ hI hSg hGa hy, ip_congr_ae_left hI (hrG i hi) (g_sub hI hSg hGa).2 he hy]
  obtain ⟨S, hS, h0⟩ := limit_sum hI hO hL hGa
    (fun π hπ => (hints π hπ).imp fun n hn => ip_eq_of_pair hI hn) hw
  obtain ⟨⟨y, hy⟩, z, hz⟩ := pair_sum_self hI hO hL hS hGa fun π hπ => (hints π hπ).elim fun n hn => ⟨_, hn⟩
  have hd := pair_sub_self hI hGa (sum_g hI hO hL hGa hS) hA hy hz
  rw [h0] at hd
  exact ⟨S, hS, h111 S hS hd⟩
