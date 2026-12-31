import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.RankThreeCocycle.HomogeneousParts
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.RankThreeCocycle.ThreeStages

namespace PadicSections
namespace B
namespace NormalFormDepthZero

open HomogeneousParts

theorem ofAdd_quotient_mk_eq_one_iff {M : Type} [AddCommGroup M] (S : AddSubgroup M) (x : M) :
    Multiplicative.ofAdd (QuotientAddGroup.mk x : M ⧸ S) = 1 ↔ x ∈ S := by
  rw [ofAdd_eq_one, QuotientAddGroup.eq_zero_iff]

theorem comm_one {G : Type} [Group G] {Q : Type} [AddCommGroup Q]
    (φ : G →* Multiplicative Q) (g h : G) : φ (g * h * g⁻¹ * h⁻¹) = 1 := by
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_comm (φ g) (φ h), mul_inv_cancel_right,
    mul_inv_cancel]

theorem nsmul_fil {E : Type} (p : ℕ) [Fact p.Prime] (wt : E → ℕ) (n r : ℕ) (y : WordCombination₃ E)
    (hy : y ∈ Fil p wt n) : (p ^ r : ℕ) • y ∈ Fil p wt (n + r) := by
  have h := (weightOfMultiple_holds p wt n r y).2 hy
  rw [← natCast_zsmul]
  push_cast
  exact h

theorem pow_one' {G : Type} [Group G] {M : Type} [AddCommGroup M] (S : AddSubgroup M)
    (φ : G →* Multiplicative (M ⧸ S)) (g : G) (q : ℕ) (y : M)
    (hg : φ g = Multiplicative.ofAdd (QuotientAddGroup.mk y : M ⧸ S)) (hy : q • y ∈ S) :
    φ (g ^ q) = 1 := by
  rw [map_pow, hg, ← ofAdd_nsmul, ← QuotientAddGroup.mk_nsmul]
  exact (ofAdd_quotient_mk_eq_one_iff S _).2 hy

section Grp
variable {p w₁ r v j : ℕ} [Fact p.Prime] {Λ : WeightedWordData p w₁} {F : Type} [Group F]
  {Φ : WordSymbolFiltration Λ r F} {δ : WordDerivationPair Λ r} {G : Type} [Group G] {α : G →* MulAut F}

theorem D_mul (s : PencilAction Φ δ v j G α) (hv : v = w₁ + j) (g h : G) (n : ℕ) (y : WordCombination₃ Λ.E)
    (hy : y ∈ Fil p Λ.wt n) :
    δ.D v j (s.u (g * h)) (s.a (g * h)) y -
      (δ.D v j (s.u g) (s.a g) y + δ.D v j (s.u h) (s.a h) y) ∈ Fil p Λ.wt (n + v + r) := by
  rw [D_lin]
  refine D_small δ hv _ _ (fun k => ?_) (fun e e' => ?_) n y hy
  · simpa using s.u_mul g h k
  · have h1 := s.a_mul g h e e'
    simpa [Fin.sum_univ_two] using h1

noncomputable def thH (s : PencilAction Φ δ v j G α) (hrv : r ≤ v) (c : G → F) (hc : IsCocycle α c)
    (N : ℕ) (hN : w₁ ≤ N) (hcN : ∀ g, c g ∈ Φ.S N) :
    G →* Multiplicative (WordCombination₃ Λ.E ⧸ Fil p Λ.wt (N + r)) :=
  MonoidHom.mk' (fun g => Multiplicative.ofAdd
      (QuotientAddGroup.mk (Φ.sg N (c g)) : WordCombination₃ Λ.E ⧸ Fil p Λ.wt (N + r)))
    (fun g h => by
      rw [← ofAdd_add, ← QuotientAddGroup.mk_add]
      exact congrArg _ ((QuotientAddGroup.eq_iff_sub_mem).2
        (cocycleSymbolAdditive_holds p w₁ r v j Λ F Φ δ G α s hrv c hc N hN hcN g h)))

noncomputable def LeadingClassHom (s : PencilAction Φ δ v j G α) (hv : v = w₁ + j) (n : ℕ) (y : WordCombination₃ Λ.E)
    (hy : y ∈ Fil p Λ.wt n) : G →* Multiplicative (WordCombination₃ Λ.E ⧸ Fil p Λ.wt (n + v + r)) :=
  MonoidHom.mk' (fun g => Multiplicative.ofAdd
      (QuotientAddGroup.mk (δ.D v j (s.u g) (s.a g) y) : WordCombination₃ Λ.E ⧸ Fil p Λ.wt (n + v + r)))
    (fun g h => by
      rw [← ofAdd_add, ← QuotientAddGroup.mk_add]
      exact congrArg _ ((QuotientAddGroup.eq_iff_sub_mem).2 (D_mul s hv g h n y hy)))

def VanishingSymbolElements (s : PencilAction Φ δ v j G α) (hv : v = w₁ + j) (hrv : r ≤ v) (c : G → F) (hc : IsCocycle α c)
    (N : ℕ) (hN : w₁ ≤ N) (hcN : ∀ g, c g ∈ Φ.S N) : Subgroup G where
  carrier := {h | thH s hrv c hc N hN hcN h = 1 ∧ ∀ n (hn : w₁ ≤ n ∧ n ≤ N) (f : F)
      (hf : f ∈ Φ.S n), LeadingClassHom s hv n (Φ.sg n f) (Φ.auxElement_mem n hn.1 f hf) h = 1}
  mul_mem' := fun {a b} ha hb => ⟨by rw [map_mul, ha.1, hb.1, one_mul],
    fun n hn f hf => by rw [map_mul, ha.2 n hn f hf, hb.2 n hn f hf, one_mul]⟩
  one_mem' := ⟨map_one _, fun _ _ _ _ => map_one _⟩
  inv_mem' := fun {a} ha => ⟨by rw [map_inv, ha.1, inv_one],
    fun n hn f hf => by rw [map_inv, ha.2 n hn f hf, inv_one]⟩

end Grp

section Main
variable {p w₁ r v j : ℕ} [Fact p.Prime] {Λ : WeightedWordData p w₁} {F : Type} [Group F]
  {Φ : WordSymbolFiltration Λ r F} {δ : WordDerivationPair Λ r} {G : Type} [Group G] {α : G →* MulAut F}

theorem cocycleSymbolHom_apply (s : PencilAction Φ δ v j G α) (hrv : r ≤ v) (c : G → F) (hc : IsCocycle α c)
    (N : ℕ) (hN : w₁ ≤ N) (hcN : ∀ g, c g ∈ Φ.S N) (g : G) :
    thH s hrv c hc N hN hcN g = Multiplicative.ofAdd
      (QuotientAddGroup.mk (Φ.sg N (c g)) : WordCombination₃ Λ.E ⧸ Fil p Λ.wt (N + r)) := rfl

theorem leadingClassHom_apply (s : PencilAction Φ δ v j G α) (hv : v = w₁ + j) (n : ℕ) (y : WordCombination₃ Λ.E)
    (hy : y ∈ Fil p Λ.wt n) (g : G) : LeadingClassHom s hv n y hy g = Multiplicative.ofAdd
      (QuotientAddGroup.mk (δ.D v j (s.u g) (s.a g) y) : WordCombination₃ Λ.E ⧸ Fil p Λ.wt (n + v + r)) := rfl

theorem mem_Hs (s : PencilAction Φ δ v j G α) (hv : v = w₁ + j) (hrv : r ≤ v) (c : G → F)
    (hc : IsCocycle α c) (N : ℕ) (hN : w₁ ≤ N) (hcN : ∀ g, c g ∈ Φ.S N) (h : G) :
    h ∈ VanishingSymbolElements s hv hrv c hc N hN hcN ↔ (Φ.sg N (c h) ∈ Fil p Λ.wt (N + r) ∧
      ∀ n, w₁ ≤ n → n ≤ N → ∀ f ∈ Φ.S n,
        δ.D v j (s.u h) (s.a h) (Φ.sg n f) ∈ Fil p Λ.wt (n + v + r)) := by
  show (thH s hrv c hc N hN hcN h = 1 ∧ ∀ n (hn : w₁ ≤ n ∧ n ≤ N) (f : F)
      (hf : f ∈ Φ.S n), LeadingClassHom s hv n (Φ.sg n f) (Φ.auxElement_mem n hn.1 f hf) h = 1) ↔ _
  simp only [cocycleSymbolHom_apply, leadingClassHom_apply, ofAdd_quotient_mk_eq_one_iff]
  exact ⟨fun h => ⟨h.1, fun n h1 h2 f hf => h.2 n ⟨h1, h2⟩ f hf⟩,
    fun h => ⟨h.1, fun n hn f hf => h.2 n hn.1 hn.2 f hf⟩⟩

theorem symbol_sub_symbol_add_mem_fil (Φ : WordSymbolFiltration Λ r F) (m : ℕ) (hm : w₁ ≤ m) (X : F) :
    ∀ t, X ∈ Φ.S (m + t) → Φ.sg m X - Φ.sg (m + t) X ∈ Fil p Λ.wt (m + r) := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro hX
    have h1 := ih (Φ.anti (by omega : m + t ≤ m + (t + 1)) hX)
    have h2 := Φ.succ_relation (m + t) (by omega) X hX
    have h3 := add_mem h1 (fil_anti p Λ.wt (by omega : m + r ≤ m + t + r) h2)
    rw [show m + (t + 1) = m + t + 1 by omega]
    convert h3 using 1
    abel

end Main

theorem cs1_of (hT : TestLeadingPartWeightBound) : NormalFormAtDepthZero := by
  intro p _ w₁ r v j i i₁ wmax Λ hn hw F _ Φ δ hδ G _ α s c hc hcov N hN hcN
  have hv := hn.hv
  have hwx : w₁ ≤ wmax := by have h := hw (Λ.x 0); rwa [Λ.x_wt] at h
  have hrw := hn.hw
  have hi := hn.hi
  have hrv : r ≤ v := by omega
  have hwN : w₁ ≤ N := by omega
  refine ⟨hcN, ?_, fun g d _ => by simpa using prj_fil p Λ.wt N d _ (Φ.auxElement_mem N hwN _ (hcN g))⟩
  intro g hg
  have hcomm : ∀ a b : G, a * b * a⁻¹ * b⁻¹ ∈ VanishingSymbolElements s hv hrv c hc N hwN hcN := fun a b =>
    ⟨comm_one _ a b, fun n hn f hf => comm_one _ a b⟩
  have hpow : ∀ a : G, a ^ (p ^ r) ∈ VanishingSymbolElements s hv hrv c hc N hwN hcN := fun a =>
    ⟨pow_one' _ _ a _ _ rfl (nsmul_fil p Λ.wt N r _ (Φ.auxElement_mem N hwN _ (hcN a))),
     fun n hn f hf => pow_one' _ _ a _ _ rfl (nsmul_fil p Λ.wt (n + v) r _
       (D_fil δ hv _ _ n _ (Φ.auxElement_mem n hn.1 f hf)))⟩
  have hsmall : ∀ a, Small α c (Φ.S (N + v + r)) a → a ∈ VanishingSymbolElements s hv hrv c hc N hwN hcN := by
    intro a ha
    refine (mem_Hs s hv hrv c hc N hwN hcN a).2 ⟨?_, fun n hn1 hn2 f hf => ?_⟩
    · exact (Φ.auxiliary_compat N (N + r) hwN (by omega) le_rfl _ (hcN a)).2 (Φ.anti (by omega) ha.1)
    · have hact := s.act a n hn1 f hf
      have h1 := (Φ.auxiliary_compat (n + v) (n + v + r) (by omega) (by omega) le_rfl _ hact.1).2
        (Φ.anti (by omega) (ha.2 f))
      have h2 := sub_mem h1 hact.2
      rwa [sub_sub_cancel] at h2
  obtain ⟨g', ⟨f, hf⟩, hg'⟩ := hcov (N + v + r) _ hcomm hpow hsmall g
  obtain ⟨hθ, hDh⟩ := (mem_Hs s hv hrv c hc N hwN hcN _).1 hg'
  have hgg : g' * (g'⁻¹ * g) = g := mul_inv_cancel_left g' g
  have h1 : Φ.sg N (c g) - Φ.sg N (c g') ∈ Fil p Λ.wt (N + r) := by
    have h := cocycleSymbolAdditive_holds p w₁ r v j Λ F Φ δ G α s hrv c hc N hwN hcN g' (g'⁻¹ * g)
    rw [hgg] at h
    have h' := add_mem h hθ
    convert h' using 1
    abel
  have KR : ∀ n, w₁ ≤ n → n ≤ N → ∀ f₁ ∈ Φ.S n, Φ.sg (n + v) (dev α g' f₁) -
      δ.D v j (s.u g) (s.a g) (Φ.sg n f₁) ∈ Fil p Λ.wt (n + v + r) := by
    intro n hn1 hn2 f₁ hf₁
    have a1 := (s.act g' n hn1 f₁ hf₁).2
    have a2 := D_mul s hv g' (g'⁻¹ * g) n _ (Φ.auxElement_mem n hn1 f₁ hf₁)
    rw [hgg] at a2
    have a3 := hDh n hn1 hn2 f₁ hf₁
    have h := sub_mem (sub_mem a1 a2) a3
    convert h using 1
    abel
  have hdevN : dev α g' f ∈ Φ.S N := hf ▸ hcN g'
  have hA : ∀ t, w₁ + t ≤ N - v - i → f ∈ Φ.S (w₁ + t) := by
    intro t
    induction t with
    | zero => intro _; rw [Nat.add_zero, Φ.top]; exact Subgroup.mem_top f
    | succ t ih =>
      intro ht
      have hfm := ih (by omega)
      have hx := KR (w₁ + t) (by omega) (by omega) f hfm
      have hdv := (Φ.auxiliary_compat (w₁ + t + v) (w₁ + t + v + i + 1) (by omega) (by omega) (by omega) _
        (s.act g' (w₁ + t) (by omega) f hfm).1).2 (Φ.anti (by omega) hdevN)
      have hDg := sub_mem hdv (fil_anti p Λ.wt (by omega : w₁ + t + v + i + 1 ≤ w₁ + t + v + r) hx)
      rw [sub_sub_cancel] at hDg
      have h := hT p w₁ r v j i i₁ Λ δ hδ hv (by omega) (s.u g) (s.a g) hg.1 hg.2 (w₁ + t) _
        (Φ.symbol_mem_P _ (by omega) f hfm) (Φ.auxElement_mem _ (by omega) f hfm) hDg
      exact (Φ.auxiliary_compat (w₁ + t) (w₁ + t + 1) (by omega) (by omega) (by omega) f hfm).1 h
  have hfm0 : f ∈ Φ.S (N - v - i) := by
    have h := hA (N - v - i - w₁) (by omega)
    rwa [Nat.add_sub_cancel' (by omega : w₁ ≤ N - v - i)] at h
  have hDy0 : δ.D v j (s.u g) (s.a g) (Φ.sg (N - v - i) f) ∈ Fil p Λ.wt N := by
    have hx := KR (N - v - i) (by omega) (by omega) f hfm0
    have hdv := (Φ.auxiliary_compat (N - v - i + v) N (by omega) (by omega) (by omega) _
      (s.act g' (N - v - i) (by omega) f hfm0).1).2 hdevN
    have h := sub_mem hdv (fil_anti p Λ.wt (by omega : N ≤ N - v - i + v + r) hx)
    rwa [sub_sub_cancel] at h
  obtain ⟨k, hk⟩ := hg.1
  have hB : ∀ t, t ≤ i → ∃ μ : ℤ, (p : ℤ) ^ (N - v - i - w₁) ∣ μ ∧
      Φ.sg (N - v - i) f - μ • vec Λ.x (s.u g) ∈ Fil p Λ.wt (N - v - i + t) := by
    intro t
    induction t with
    | zero => intro _; exact ⟨0, dvd_zero _, by simpa using Φ.auxElement_mem _ (by omega) f hfm0⟩
    | succ t ih =>
      intro ht
      obtain ⟨μ, hμ, hy⟩ := ih (by omega)
      have hP : Φ.sg (N - v - i) f - μ • vec Λ.x (s.u g) ∈ Λ.P :=
        sub_mem (Φ.symbol_mem_P _ (by omega) f hfm0) (AddSubgroup.zsmul_mem _ (vec_mem_P _) _)
      obtain ⟨μ', hμ', hy'⟩ := peel δ hv (s.u g) (s.a g) k hk (N - v - i + t) (by omega) _ hP hy
        (fun d hd => by
          rw [D_sub_smul, ← lengthProjHom_apply, map_sub, map_zsmul, lengthProjHom_apply, lengthProjHom_apply,
            prj_D_vec δ _ _ d hd, smul_zero, sub_zero]
          exact fil_anti p Λ.wt (by omega : N - v - i + t + v + 1 ≤ N) (prj_fil _ _ _ _ _ hDy0))
      refine ⟨μ + μ', dvd_add hμ ((pow_dvd_pow _ (by omega)).trans hμ'), ?_⟩
      rw [add_smul, ← sub_sub]
      exact hy'
  obtain ⟨μ, hμ, hyi⟩ := hB i le_rfl
  obtain ⟨f₀, hf₀, hf₀s⟩ := Φ.pow (s.u g) (N - v - i) (by omega) μ hμ
  have hf' : f₀⁻¹ * f ∈ Φ.S (N - v - i) := mul_mem (inv_mem hf₀) hfm0
  have hm := Φ.symbolMul (N - v - i) (by omega) f₀ hf₀ (f₀⁻¹ * f) hf'
  rw [mul_inv_cancel_left] at hm
  have hC : Φ.sg (N - v - i) (f₀⁻¹ * f) - (Φ.sg (N - v - i) f - μ • vec Λ.x (s.u g)) ∈
      Fil p Λ.wt (N - v - i + r) := by
    have h := sub_mem (neg_mem hm) hf₀s
    convert h using 1
    abel
  have hf'F : Φ.sg (N - v - i) (f₀⁻¹ * f) ∈ Fil p Λ.wt (N - v - i + i) := by
    have h := add_mem (fil_anti p Λ.wt (by omega : N - v - i + i ≤ N - v - i + r) hC) hyi
    rwa [sub_add_cancel] at h
  have hf'S : f₀⁻¹ * f ∈ Φ.S (N - v - i + i) :=
    (Φ.auxiliary_compat (N - v - i) (N - v - i + i) (by omega) (by omega) (by omega) _ hf').1 hf'F
  have e1 : N - v - i + i = N - v := by omega
  refine ⟨μ, f₀⁻¹ * f, e1 ▸ hf'S, by rwa [show N - v - w₁ - i = N - v - i - w₁ by omega], ?_⟩
  have hK : ∀ n, N - i + r ≤ n → Fil p Λ.wt n ≤ Fil p Λ.wt (N + (r - i)) :=
    fun n hn => fil_anti p Λ.wt (by omega)
  rw [hf] at h1
  have h2 := symbol_sub_symbol_add_mem_fil Φ (N - i) (by omega) (dev α g' f) i
    (by rwa [Nat.sub_add_cancel (by omega : i ≤ N)])
  rw [Nat.sub_add_cancel (by omega : i ≤ N)] at h2
  have h3 := KR (N - v - i) (by omega) (by omega) f hfm0
  rw [show N - v - i + v = N - i by omega] at h3
  have h5 := symbol_sub_symbol_add_mem_fil Φ (N - v - i) (by omega) (f₀⁻¹ * f) i hf'S
  rw [e1] at h5
  have h4 : δ.D v j (s.u g) (s.a g) (Φ.sg (N - v - i) f) - δ.D v j (s.u g) (s.a g)
      (Φ.sg (N - v) (f₀⁻¹ * f) + μ • vec Λ.x (s.u g)) ∈ Fil p Λ.wt (N - v - i + r + v) := by
    rw [← D_sub]
    refine D_fil δ hv _ _ _ _ ?_
    have h := sub_mem h5 hC
    convert h using 1
    abel
  have h := add_mem (add_mem (sub_mem (hK _ (by omega) h1) (hK _ (by omega) h2))
    (hK _ (by omega) h3)) (hK _ (by omega) h4)
  convert h using 1
  abel

end NormalFormDepthZero

theorem normalFormDepthZero_of_leadingPartWeightBound (h : TestLeadingPartWeightBound) : NormalFormAtDepthZero := NormalFormDepthZero.cs1_of h

end B
end PadicSections
