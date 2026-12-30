import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.GermIndependence
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.GaloisFormArtin
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.Points
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaloisForms.Pole

noncomputable section
namespace ArtinSoluble.C.Mix
open Iwasawa System Expansion PowerSeries Lines
open PadicHodge (Qp)

variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K L : LimitField p} {S T U : Set (Place p)} {w : Place p}
  {W : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Coef p W] {fr : Frame t K}

theorem exists_frame (ht : t.Good) (hK : t.Over K) : Nonempty (Frame t K) := by
  let b (X : Set (Place p)) : 𝔾 p := Classical.epsilon fun g => g⁻¹ • B.place 1 ∈ X
  have hb (g : 𝔾 p) : (b ((g⁻¹ • B.place 1).prime K))⁻¹ • B.place 1 ∈ (g⁻¹ • B.place 1).prime K :=
    Classical.epsilon_spec (p := fun x : 𝔾 p => x⁻¹ • B.place 1 ∈ (g⁻¹ • B.place 1).prime K) ⟨g, 1, one_mem _, one_smul _ _⟩
  clear_value b
  have (g : 𝔾 p) : ∃ s, (g : 𝔾 p ⧸ K.toSubgroup) = ↑(B.dec 1 s * b ((g⁻¹ • B.place 1).prime K)) := by
    obtain ⟨k, hk, e⟩ := hb g
    generalize b _ = x at e ⊢
    obtain ⟨s, h⟩ := B.exists_dec 1 (x := g * k⁻¹ * x⁻¹) (Place.mem_D.2 (by simp [mul_smul, ← e]))
    exact ⟨s, by rw [h, inv_mul_cancel_right, QuotientGroup.mk_mul_of_mem _ (inv_mem hk)]⟩
  choose s hs using this
  let e := (Fintype.equivFin (t.Off K)).symm
  exact ⟨_, fun i => b (((e i).1.out⁻¹ • B.place 1).prime K), fun i => s (e i).1.out, fun i j h => congrArg b
    ((Place.prime_eq_of_mem (hb _)).symm.trans ((Place.prime_eq_of_mem h).trans (Place.prime_eq_of_mem (hb _)))), e, fun i => (e i).1.out_eq.symm.trans (hs _)⟩

variable (fr) in
theorem Frame.exists_isSen {χ : K.toSubgroup →* (𝕌 p)ˣ} (h : IsCh T χ) : ∃ c, fr.IsSen χ c := by
  obtain ⟨L, e⟩ := GaloisFormGerms.exists_ker h
  choose c hc using GaloisFormGerms.exists_sen B L
  exact ⟨_, (GaloisFormGerms.isSen_iff _ _ _).2 fun i => e ▸ hc (B.dec 1 (fr.s i) * fr.base i)⟩

variable {Δ : fr.Form T W} (hp : p ≠ 2) (ht : t.Good)
include hp ht

variable (fr W) in
theorem Frame.exists_isXi (hK : t.Over K) (hT : IsLevel K T) (et : (etale t T).Nonempty) : ∃ Δ : fr.Form T W, fr.IsXi Δ := by
  have := zpFinite hT
  obtain ⟨z, hz⟩ := et
  exact (Gal.exists_isGal (fr.defect ht hK hT hz) (isRep_universalChar W hT)).imp fun _ h => ⟨z, hz, h⟩

variable (W) in
theorem xiGerms_spec {χ : K.toSubgroup →* (𝕌 p)ˣ} (a : At t T χ) :
    ∃ (fr : Frame t K) (Δ : fr.Form T W) (c : _), fr.IsXi Δ ∧ fr.IsSen χ c ∧ xiGerms t W K T χ = along Δ (pt W T χ) c := by
  obtain ⟨fr⟩ := exists_frame ht a.le
  obtain ⟨Δ, h⟩ := fr.exists_isXi W hp ht a.le a.level a.et
  obtain ⟨c, s⟩ := fr.exists_isSen a.toIsCh
  exact Classical.epsilon_spec (p := fun f => ∃ (fr : Frame t K) (Δ : fr.Form T W) (c : _), fr.IsXi Δ ∧ fr.IsSen χ c ∧ f = along Δ (pt W T χ) c)
    ⟨_, fr, Δ, c, h, s, rfl⟩

theorem Frame.IsXi.isForm (hK : t.Over K) (hT : IsLevel K T) (h : fr.IsXi Δ) : fr.IsForm Δ := by
  have := zpFinite hT
  obtain ⟨z, hz, h⟩ := h
  refine ⟨fun x _ i => ?_, fun x _ i j n _ => ?_⟩
  · obtain ⟨b, hb, e⟩ := GaloisFormGerms.slot h x i
    have co := IsSymbol.cocycle hb (fun g => (primeSet_etale ht hK hT).stable g g.2) hz
    have ik (g : ↥((fr.place i).D ⊓ K.toSubgroup)) : inK K.toSubgroup g = Subgroup.inclusion inf_le_right g := dif_pos g.2.2
    simp only [e, ik]
    exact ⟨fun g k => co.mul (Subgroup.inclusion inf_le_right g) (Subgroup.inclusion inf_le_right k),
      co.cont.comp (continuous_inclusion Set.inter_subset_right), by simp⟩
  · obtain ⟨f, e⟩ := h.alternating
    rw [← Gal.app_single (Δ := Δ), ← Gal.app_single (Δ := Δ), e]
    exact f.map_swap (fun i => .single (x i) 1) n

theorem Frame.IsXi.norm (hK : t.Over K) (hT : IsLevel K T) (h : fr.IsXi Δ) (hw : w ∉ T) {φ : K.toSubgroup} (hφ : w.IsFrob K φ)
    {Δ' : fr.Form (T ∪ w.prime K) W} (h' : fr.IsXi Δ') :
    ∃ u, IsUnit u ∧ ∀ χ c, IsPt T χ → IsOfFinOrder χ → fr.IsSen (up χ) c → val Δ' χ c = ev T W χ (u * (1 - of W (toCl _ T φ))) * val Δ χ c := by
  obtain ⟨u, hu, H⟩ := GaloisFormGerms.IsUniversalGaloisForm.norm h ht hK hT hw hφ h'
  refine ⟨u, hu, fun χ c hχ _ s => ?_⟩
  have e := IsPt.eq_ev (χ := χ) ⟨fun v k => hχ.unr v fun m => k (.inl m), hχ.pro⟩ (hT.union (w.isPrimeSet_prime K))
    ((ev T W χ).comp (lower K.toSubgroup W Set.subset_union_left)) fun g => by simp [hχ.ev_of hT]
  have := H (𝕌 p) (ev T W χ).toRingHom (ev _ W χ).toRingHom c (DFunLike.congr_fun e) fun i g hg => by
    obtain ⟨-, g, e : up χ g = 1, rfl⟩ := s.mem i g hg
    simp [hχ.ev_of hT, e]
  rw [GaloisFormGerms.ap_eq, GaloisFormGerms.ap_eq] at this
  rw [map_mul, mul_assoc]; exact this

theorem GaloisFormGerms.sim_xiGerms {ι : Type} [Fintype ι] [DecidableEq ι] {σ : ι → 𝔾 p} {Δ : (ι → 𝔾 p) → Iwasawa W (Cl K.toSubgroup T)}
    {χ : K.toSubgroup →* (𝕌 p)ˣ} (h : IsUniversalGaloisForm t Δ) (a : At t T χ) (l : Lists t K σ) {c : ι → _} (s : ∀ i, Sen B (χ.ker.map K.toSubgroup.subtype) (σ i) (c i)) :
    Sim t (fun l => ap (ser (pt W T χ) l) Δ c) (xiGerms t W K T χ) := by
  obtain ⟨fr, Δ', c', h', s', e⟩ := xiGerms_spec W hp ht a
  rw [e, along_eq]
  exact IsUniversalGaloisForm.sim h' h ht a fr.bij l ((isSen_iff _ _ _).1 s') s

theorem Frame.IsXi.sim (h : fr.IsXi Δ) {χ : K.toSubgroup →* (𝕌 p)ˣ} (a : At t T χ) {c} (hc : fr.IsSen χ c) :
    Sim t (along Δ (pt W T χ) c) (xiGerms t W K T χ) := by
  rw [GaloisFormGerms.along_eq]; exact GaloisFormGerms.sim_xiGerms hp ht h a fr.bij ((GaloisFormGerms.isSen_iff _ _ _).1 hc)

theorem GaloisFormGerms.artin {χ : K.toSubgroup →* (𝕌 p)ˣ} (a : At t T χ) (L : LimitField p) (hL : L.toSubgroup ≤ K.toSubgroup) (ψ : K.toSubgroup →* (𝕌 p)ˣ)
    (hψ : IsCh T ψ) (e : ∀ g : K.toSubgroup, ↑g ∈ L ↔ ψ g = 1) :
    Sim (K := K) (T := T) t (fun l => xiGerms t W L T (χ.comp (Subgroup.inclusion hL)) (l.comp (Cl.map hL subset_rfl)))
      fun l => ∏ i ∈ Finset.range (orderOf ψ), xiGerms t W K T (χ * ψ ^ i) l := by
  have a' : At t T (χ.comp (Subgroup.inclusion hL)) := ⟨a.res hL, fun g k => a.le g (hL k), a.et⟩
  have := zpFinite a'.level
  obtain ⟨fr, Δ, -, ⟨z, hz, h⟩, -⟩ := xiGerms_spec W hp ht a
  obtain ⟨τ, hτ⟩ := Selmer.exists_cosetReps (σ := Fin (orderOf ψ)) hL (by simpa using hψ.relIndex e)
  have ls := Lists.up fr.bij ht a.le hτ fun x hx y hy k => (e (⟨y, hy⟩ * ⟨x, hx⟩)).2 (by
    rw [map_mul, mul_comm, ← map_mul]; exact (e _).1 k)
  obtain ⟨Δ', h'⟩ := Gal.exists_isGal (ι := Fin fr.n × Fin (orderOf ψ))
    (by rw [Fintype.card_congr ls.choose]; exact defect_off ht a'.le a'.level hz) (isRep_universalChar W a'.level)
  obtain ⟨N, hN⟩ := exists_ker a'.toIsCh
  choose c hc using fun i => exists_sen B N (B.dec 1 (fr.s i) * fr.base i)
  rw [← hN] at hc
  obtain ⟨u, hu, H⟩ := artin_ser (fr.defect ht a.le a.level hz) hψ e hτ a.toIsCh h h' c
  have s1 := sim_xiGerms hp ht ⟨z, hz, h'⟩ a' ls fun x => (hc x.1).conj (by
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨⟨_, (e _).2 (ψ.normal_ker.conj_mem (Subgroup.inclusion hL g) ((e _).1 g.2) ⟨_, hτ.mem x.2⟩)⟩,
      χ.normal_ker.conj_mem (Subgroup.inclusion hL g) hg ⟨_, hτ.mem x.2⟩, rfl⟩)
  have s2 (n : Fin (orderOf ψ)) := sim_xiGerms hp ht ⟨z, hz, h⟩ ⟨a.mul (hψ.pow n), a.le, a.et⟩ fr.bij fun i => (hc i).mono (by
    rintro _ ⟨g, hg : χ (Subgroup.inclusion hL g) = 1, rfl⟩
    exact ⟨Subgroup.inclusion hL g, by simp [hg, (e (Subgroup.inclusion hL g)).1 g.2], rfl⟩)
  simp only [Finset.prod_range]
  exact sim_trans (sim_comp hL subset_rfl (sim_symm s1)) (sim_trans ⟨u, hu, fun l hl => H l fun i g hg =>
    ser_one W a'.toIsCh (Lists.off fr.bij ht a.le i) (comp_mem hL subset_rfl hl) ((hc i).mem g hg)⟩ (sim_prod s2))

variable (W) in
theorem isGerms_xiGerms : IsGerms t (xiGerms t W) := by
  refine ⟨fun {K T χ} a => ?_, fun {K T χ} a => ?_, fun {K T χ} a => ?_, fun a => GaloisFormGerms.artin hp ht a⟩
  all_goals
    have := zpFinite a.level
    obtain ⟨fr, Δ, c, h, s, e⟩ := xiGerms_spec W hp ht a
    rw [e]
  · intro n
    simp only [along, coeff_mk, Gal.app]
    rw [← Finset.sum_fn]
    exact sum_mem fun g _ => Subalgebra.smul_mem _ (PolyFn.comp_mem (V t K T).subtype (a.smooth.poly n (Δ g))) (∏ i, c i (g i))
  · intro l _ n x hx
    obtain ⟨σ, e, H⟩ := GaloisFormGerms.exists_double (pt W T χ) l
    simpa only [GaloisFormGerms.along_eq, GaloisFormGerms.ap_eq, map_sum, map_smul, e] using H _ _ _ hx
  · intro w hw φ hφ
    have hT := a.level.union (w.isPrimeSet_prime K)
    have := zpFinite hT
    have a' : At t _ χ := ⟨a.mono hT Set.subset_union_left, a.le, a.et.imp fun _ h => ⟨.inl h.1, h.2⟩⟩
    obtain ⟨Δ', h'⟩ := fr.exists_isXi W hp ht a.le hT a'.et
    obtain ⟨u, hu, H⟩ := GaloisFormGerms.IsUniversalGaloisForm.norm h ht a.le a.level hw hφ h'
    refine GaloisFormGerms.sim_trans (GaloisFormGerms.sim_comp le_rfl Set.subset_union_left (GaloisFormGerms.sim_symm (h'.sim hp ht a' s)))
      ⟨_, GaloisFormGerms.norm_unit a.smooth hu, fun l hl => ⟨_, constantCoeff_ser _ l _, ?_⟩⟩
    simp only [GaloisFormGerms.along_eq]
    rw [H _ (ser (pt W T χ) l) _ c (fun x => by rw [ser_push, a.pt_lower hT]) fun i g hg =>
      (GaloisFormGerms.ser_one W a.toIsCh (GaloisFormGerms.Lists.off fr.bij ht a.le i) hl (((GaloisFormGerms.isSen_iff _ _ _).1 s i).mem g hg)).2, map_sub, map_one, ser_of, a.pt_of,
      show ∀ x, bin W (𝕌 p) x = PowerSeries.map (Z.ofZp p) (binomialSeries ℤ_[p] (Multiplicative.toAdd x : ℤ_[p])) from
        fun x => PowerSeries.ext fun n => by simp [coeff_bin, Coef.zp]]

variable (W) in
theorem pole (hK : t.Over K) (hT : IsLevel K T) (h : t.HasPole K T) : ∃ u : 𝕌 p, ‖u‖ = 1 ∧ ∀ l ∈ V t K T, ∃ c,
    Lead (nPrimes K.toSubgroup (etale t T) - 1) (thetaZeroGerms t K T 1 l) (u * c) ∧
    Lead (nPrimes K.toSubgroup (etale t T) - 1) (xiGerms t W K T 1 l) c := by
  have := Classical.decEq (t.Off K)
  have := zpFinite hT
  obtain ⟨r, w, R, u, hw, hu, Hz⟩ := h
  rw [nPrimes_eq (u := w) ⟨hw.mem, fun v k => (hw.bij v k).exists, fun i j g hg e =>
    (hw.bij _ (hw.mem j)).unique ⟨g, hg, e⟩ ⟨1, one_mem _, one_smul _ _⟩⟩, Fintype.card_fin, Nat.add_sub_cancel]
  obtain ⟨Δ, h⟩ := Gal.exists_isGal (defect_off ht hK hT (hw.mem 0)) (isRep_universalChar W hT)
  obtain ⟨v, Hg⟩ := Gal.lead_gal W hT hw R (primeSet_etale ht hK hT).stable (hw.mem 0) h
  choose c hc using fun σ : t.Off K => GaloisFormGerms.exists_sen B K σ.1.out
  have a : At t T (1 : K.toSubgroup →* (𝕌 p)ˣ) := ⟨.one hT, hK, _, hw.mem 0⟩
  obtain ⟨x, hx, Hs⟩ := GaloisFormGerms.sim_symm (GaloisFormGerms.sim_xiGerms hp ht ⟨_, hw.mem 0, h⟩ a (σ := fun σ : t.Off K => σ.1.out) ⟨.refl _, fun σ => σ.1.out_eq.symm⟩
    fun σ => (hc σ).mono fun g k => ⟨⟨g, k⟩, rfl, rfl⟩)
  have hv : ‖x * algebraMap W (𝕌 p) v‖ = 1 := by
    rw [norm_mul, hx, one_mul, ← GaloisFormGerms.norm_unit a.smooth (v.isUnit.map (algebraMap W (Iwasawa W _))), AlgHom.commutes]
  refine ⟨u / (x * algebraMap W _ v), by rw [norm_div, hu, hv, div_one], fun l hl => ⟨x * algebraMap W _ v * emb (R.det l), ?_, ?_⟩⟩
  · rw [← mul_assoc, div_mul_cancel₀ _ (norm_ne_zero_iff.1 (ne_zero_of_eq_one hv))]
    exact Hz l fun w hw g i hi => by simp [hl w hw i (w.I_le_D hi)]
  obtain ⟨Δ₀, G1, G2⟩ := Hg l
  obtain ⟨q, q1, q2⟩ := Hs l hl
  choose b b1 b2 using G1
  rw [← G2 (𝕌 p) emb c (fun σ m => (hc σ).wt _ ?_) fun σ => ?_]
  · refine ⟨q * ∑ g ∈ Fintype.piFinset fun i => (c i).support, (∏ i, c i (g i)) • PowerSeries.map (algebraMap W _) (b g), ?_, ?_⟩
    · rw [q2, mul_left_comm, Finset.mul_sum, ← a.eq_pt ((Algebra.ofId W _).comp (aug W _)) (by simp)]
      refine congrArg _ ((GaloisFormGerms.ap_eq _ _).trans (Finset.sum_congr rfl fun g _ => ?_))
      rw [← map_ser, b1]; simp
    · rw [map_mul, q1, mul_assoc, ← Gal.app_mul, map_sum]
      refine congrArg _ (Finset.sum_congr rfl fun g _ => ?_)
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_smul, coeff_map, coeff_zero_eq_constantCoeff_apply, b2, map_mul, Coef.zp]
      simp only [← Algebra.algebraMap_eq_smul_one, GaloisFormGerms.emb_algebraMap_padicInt, smul_eq_mul]
  · have ik (g : ↥((σ.1.out⁻¹ • B.place 1).D ⊓ K.toSubgroup)) : inK K.toSubgroup g = Subgroup.inclusion inf_le_right g := dif_pos g.2.2
    simp only [GaloisFormGerms.isLocalContinuousHom_iff, ik, map_mul, toAdd_mul, add_smul, implies_true, true_and]
    have : Continuous fun x : ℤ_[p] => x • (1 : Qp p) := by
      simp only [← Algebra.algebraMap_eq_smul_one]; exact (continuous_algebraMap ℚ_[p] (Qp p)).comp continuous_subtype_val
    exact this.comp ((m.comp (toCl _ T)).continuous.comp (continuous_inclusion Set.inter_subset_right))
  · refine (P.HasWt.zero.congr (.of_forall fun s => ?_)).wtHom_eq
    rw [hl _ (IsOff.mixed σ.2), toAdd_one, zero_smul]
    unfold inK; split_ifs
    exacts [GaloisFormGerms.mem_D.2 ⟨s, rfl⟩, one_mem _]

end ArtinSoluble.C.Mix
