import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Bounds.ResidualModule
import Gln.ArtinConjecture.SolubleLayers.Algebra.CohenMacaulay.BigCohenMacaulay
namespace ArtinSoluble.R.Iota
open Bounds
open DiscreteCohomology Setting
variable {p : ℕ} [hp : Fact p.Prime] {D : Setting p} {A V : Type} [CommRing A] [AddCommGroup V] [Module A V]
  {T : D.Tower} {ρ : Representation A D.GK V} {B B' L : D.Layer} {h h' : D.GK → V}
  {lam : ℤ_[p]ˣ} {𝔫 : Ideal A} {k k' A' : Type} [AddCommGroup k] [Module A k] [CommRing A'] [AddCommGroup k'] [Module A' k']

theorem chars_map {ψ : D.GK → k} (h : ψ ∈ B.chars A k) (f : k →+ k') : (fun g => f (ψ g)) ∈ B.chars A' k' :=
  ⟨⟨h.1.1.comp₂ h.1.1 fun a _ => f a, fun a b ha hb => by simp [h.1.2 a b ha hb]⟩, fun w hw g h1 h2 => by simp [h.2 w hw g h1 h2]⟩

theorem exists_dual (B : D.Layer) : ∃ s : Finset D.GK, ((∀ x ∈ s, (x : 𝔾 p) ∈ B.U ⊓ D.K1) ∧
    ∀ χ ∈ B.chars (ZMod p) (ZMod p), (∀ x ∈ s, χ x = 0) → ∀ g : D.GK, (g : 𝔾 p) ∈ B.U ⊓ D.K1 → χ g = 0) ∧
    ∀ x ∈ s, ∃ χ ∈ B.chars (ZMod p) (ZMod p), χ x = 1 ∧ ∀ y ∈ s, y ≠ x → χ y = 0 := by
  classical
  obtain ⟨s, hs⟩ := exists_minimal_of_wellFoundedLT (fun s : Finset D.GK => (∀ x ∈ s, (x : 𝔾 p) ∈ B.U ⊓ D.K1) ∧
      ∀ χ ∈ B.chars (ZMod p) (ZMod p), (∀ x ∈ s, χ x = 0) → ∀ g : D.GK, (g : 𝔾 p) ∈ B.U ⊓ D.K1 → χ g = 0) (by
    set H := B.U ⊓ D.K1
    obtain ⟨s, h1, h2⟩ := ArtinSoluble.exists_generators (K := H) (isLevel_pPlaces _).toIsPrimeSet
    refine ⟨s.subtype _, fun x hx => h1 _ (Finset.mem_subtype.1 hx), fun χ hχ h0 g hg => ?_⟩
    obtain ⟨Z, hZK, hZ⟩ := exists_zeros H hχ.1
    let f : H.toSubgroup →* Multiplicative (ZMod p) := .mk' (fun g => .ofAdd (χ ⟨g, D.K1_le_K g.2.2⟩)) fun a b =>
      hχ.1.2 ⟨a, D.K1_le_K a.2.2⟩ ⟨b, D.K1_le_K b.2.2⟩ a.2 b.2
    have hf (g : H.toSubgroup) : (g : 𝔾 p) ∈ Z ↔ f g = 1 := (hZ ⟨g, D.K1_le_K g.2.2⟩).trans (and_iff_right g.2)
    have le : Z ≤ H := fun g hg => ((hZ ⟨g, hZK hg⟩).1 hg).1
    have := h2 Z ⟨Z.isOpen, le, fun a ha u hu => (hf (⟨a, ha⟩ * ⟨u, le hu⟩ * ⟨a, ha⟩⁻¹)).2 (f.normal_ker.conj_mem _ ((hf ⟨u, le hu⟩).1 hu) _),
      1, fun a ha => (hf (⟨a, ha⟩ ^ p ^ 1)).2 (by rw [map_pow]; exact Multiplicative.toAdd.injective (by simp))⟩
      fun w hw g hg => (hZ ⟨g, D.K1_le_K hg.2.2⟩).2 ⟨hg.2, hχ.2 w hw _ hg.1 hg.2⟩
    exact ((hZ g).1 (this.ge.trans (sup_le ((Subgroup.closure_le _).2 fun x hx =>
      (hZ ⟨x, D.K1_le_K (h1 x hx).2⟩).2 ⟨h1 x hx, h0 _ (Finset.mem_subtype.2 hx)⟩) le_rfl) hg)).2)
  refine ⟨s, hs.1, fun x hx => by_contra fun hn => hs.not_prop_of_lt (Finset.erase_ssubset hx)
    ⟨fun y hy => hs.1.1 y (Finset.mem_of_mem_erase hy), fun χ hχ h0 => hs.1.2 χ hχ fun y hy => ?_⟩⟩
  rcases eq_or_ne y x with rfl | e
  · exact by_contra fun h => hn ⟨(χ y)⁻¹ • χ, Submodule.smul_mem _ _ hχ, inv_mul_cancel₀ h,
      fun z hz e => by simp [h0 z (Finset.mem_erase.2 ⟨e, hz⟩)]⟩
  · exact h0 y (Finset.mem_erase.2 ⟨e, hy⟩)

theorem exists_shapiro (hB : B.Abelian) (e : V ≃ₗ[A] (ZMod p → k))
    (he : ∀ g : D.GK, (g : 𝔾 p) ∈ B.U → ∀ v j, e (ρ g v) (D.rot g + j) = e v j) {ψ : D.GK → k} (hψ : ψ ∈ B.chars A k) :
    ∃ h ∈ Z1p ρ B.U, ∀ g : D.GK, (g : 𝔾 p) ∈ D.K1 → e (h g) 0 = ψ g := by
  have (j : ZMod p) : ∃ t : D.GK, (t : 𝔾 p) ∈ B.U ∧ D.rot t = j ∧ (j = 0 → t = 1) := by
    rcases eq_or_ne j 0 with rfl | h
    · exact ⟨1, B.U.one_mem, D.rot_one, fun _ => rfl⟩
    · obtain ⟨t, h1, h2, -⟩ := hB.exists_rot j
      exact ⟨⟨t, B.le_K h1⟩, h1, h2, fun e => (h e).elim⟩
  choose t tB tr t0 using this
  have rm (a b : D.GK) (ha : (a : 𝔾 p) ∈ B.U) : D.rot (a * b : D.GK) = D.rot a + D.rot b := D.rot_mul_Kω (B.le_Kω ha) (D.K_le_F b.2)
  obtain ⟨c, hc⟩ : ∃ c : D.GK → ZMod p → D.GK, ∀ g j, c g j = (t j)⁻¹ * g * t (j - D.rot g) := ⟨_, fun _ _ => rfl⟩
  have cm (g : D.GK) (hg : (g : 𝔾 p) ∈ B.U) (j : ZMod p) : (c g j : 𝔾 p) ∈ B.U.toSubgroup ⊓ D.K1.toSubgroup := by
    have m : (c g j : 𝔾 p) ∈ B.U := by rw [hc]; exact B.U.mul_mem (B.U.mul_mem (B.U.inv_mem (tB _)) hg) (tB _)
    have := rm (t j) (c g j) (tB j)
    rw [show t j * c g j = g * t (j - D.rot g) by rw [hc]; group, rm _ _ hg, tr, tr] at this
    exact ⟨m, D.mem_K1.2 ⟨B.le_Kω m, by linear_combination -this⟩⟩
  have c1 (g : D.GK) (hg : (g : 𝔾 p) ∈ D.K1) (j : ZMod p) : c g j = (t j)⁻¹ * g * t j := by rw [hc, (D.mem_K1.1 hg).2, sub_zero]
  obtain ⟨h, hh⟩ : ∃ h : D.GK → V, ∀ g j, e (h g) j = ψ (c g j) := ⟨fun g => e.symm fun j => ψ (c g j), by simp⟩
  have mul (a b : D.GK) (ha : (a : 𝔾 p) ∈ B.U) (hb : (b : 𝔾 p) ∈ B.U) : h (a * b) = h a + ρ a (h b) := by
    refine e.injective (funext ((add_left_surjective (D.rot a)).forall.2 fun j => ?_))
    rw [map_add, Pi.add_apply, he a ha, hh, hh, hh]
    refine (congrArg ψ ?_).trans (hψ.1.2 _ _ (cm a ha _) (cm b hb _))
    rw [hc, hc, hc, rm a b ha]; simp [mul_assoc]
  have zero (g : D.GK) (hg : ∀ j, ψ (c g j) = 0) : h g = 0 := e.injective (funext fun j => by simp [hh, hg])
  obtain ⟨Z, -, hZ⟩ := exists_zeros (B.U ⊓ D.K1) hψ.1
  obtain ⟨U, hU, hn⟩ := LimitField.exists_normal_le Z
  refine ⟨h, ⟨⟨⟨⟨U, hn⟩, fun a u ha hu hu' => ?_⟩, mul⟩, fun w hw g hI hg => zero g fun j => hψ.2 ((t j : 𝔾 p)⁻¹ • w) (by simpa) _ ?_ (cm g hg j)⟩,
    fun g hg => by simp [hh, c1 g hg, t0]⟩
  · rw [mul a u ha hu, zero u fun j => ((hZ _).1 (hU (by rw [c1 u ((hZ u).1 (hU hu')).1.2]; exact hn.conj_mem' _ hu' _))).2]; simp
  · rw [c1 g (D.K1_unram w ⟨hI, D.K_le_F g.2⟩), Place.mem_I_smul]; simpa [mul_assoc]

theorem exists_full (I : Iota T lam 𝔫 ρ) (hk : ∀ a : A ⧸ 𝔫, ¬ IsUnit a → IsNilpotent a) :
    ∃ e B₀, T.Bot B₀ ∧ ∀ B ≤ B₀, T.Bot B → I.Full e B := by
  classical
  obtain ⟨e, B₀, L, hW, he, hσ⟩ := I.exists_equiv
  refine ⟨e, B₀, hW.isOver.bot, fun B l hB => ?_⟩
  have triv (g : D.GK) (hg : (g : 𝔾 p) ∈ B.U) (h1 : (g : 𝔾 p) ∈ D.K1) (v : V) : ρ g v = v :=
    e.injective (funext fun j => by simpa [(D.mem_K1.1 h1).2] using he g (l hg) v j)
  have tot (h : D.GK → V) (hh : h ∈ Z1p ρ B.U) := hW.total B l hB h hh fun _ => trivial
  have cob : ∀ h ∈ B1 ρ B.U, I.rel B h 0 := fun h ⟨m, hm⟩ =>
    I.congr ((hW.anti hB l).coboundary m trivial) (fun g hg => (hm g hg).symm) fun _ _ _ => rfl
  refine ⟨hB, fun g hg => he g (l hg), hσ, triv, tot, fun ψ hψ => ?_, cob, fun r x hx h1 h0 =>
    (hW.anti hB l).loc r (fun _ => trivial) x hx h1 fun d hd => ⟨0, trivial, by simpa using h0 d hd⟩⟩
  obtain ⟨s, ⟨hs, det⟩, dual⟩ := exists_dual B
  have det' {h φ φ'} (r : I.rel B h φ) (m : φ' ∈ B.chars A (A ⧸ 𝔫)) (h0 : ∀ x : s, φ x = φ' x) : I.rel B h φ' := by
    have : Module (ZMod p) (A ⧸ 𝔫) := AddCommGroup.zmodModule fun x => by
      rw [nsmul_eq_mul, show (p : A ⧸ 𝔫) = 0 from Ideal.Quotient.eq_zero_iff_mem.2 I.p_mem, zero_mul]
    exact I.congr r (fun _ _ => rfl) fun g hg h1 => sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff (ZMod p) _).1 fun f =>
      det _ (chars_map (sub_mem (I.char r) m) f.toAddMonoidHom) (fun x hx => by simp [h0 ⟨x, hx⟩]) g ⟨hg, h1⟩)
  have (x : s) : ∃ h φ, I.rel B h φ ∧ ∀ y : s, e (h y) 0 = if y = x then 1 else 0 := by
    obtain ⟨χ, hχ, h1, h0⟩ := dual x x.2
    have f : ZMod p →+* A ⧸ 𝔫 := ZMod.castHom (ringChar.dvd (R := A ⧸ 𝔫) (Ideal.Quotient.eq_zero_iff_mem.2 I.p_mem)) _
    obtain ⟨h, hh, hv⟩ := exists_shapiro hB.bottom.isAnticyclotomic.abelian e (fun g hg => he g (l hg)) (chars_map hχ f.toAddMonoidHom)
    obtain ⟨φ, r⟩ := tot h hh
    refine ⟨h, φ, r, fun y => ?_⟩
    rw [hv y (hs y y.2).2]
    split_ifs with e
    · simp [e, h1]
    · simp [h0 y y.2 (Subtype.coe_ne_coe.2 e)]
  choose h φ r hv using this
  let F := Fintype.linearCombination (A ⧸ 𝔫) fun x y : s => φ x y
  have key (c : s → A ⧸ 𝔫) : ∃ h φ, I.rel B h φ ∧ (∀ y : s, e (h y) 0 = c y) ∧ ∀ y : s, φ y = F c y := by
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective.comp_left c
    refine ⟨∑ x, c x • h x, ∑ x, c x • φ x, ?_, fun y => ?_, fun y => ?_⟩
    · exact Finset.sum_hom_rel (r := I.rel B) (cob 0 (zero_mem _)) fun x _ _ => I.add (I.smul _ (r x))
    · simp [hv, Algebra.smul_def]
    · simp [F, Fintype.linearCombination_apply, Algebra.smul_def]
  obtain ⟨c, hc⟩ := (CA.bijective_of_injective hk (Pi.basisFun _ s) (Pi.basisFun _ s) F ((injective_iff_map_eq_zero _).2 fun c hc => by
    obtain ⟨h, φ, r, h1, h2⟩ := key c
    obtain ⟨m, hm⟩ := I.inj (det' r (zero_mem _) fun y => by rw [h2, hc]; rfl)
    ext y
    simp [← h1, hm y (hs y y.2).1, triv y (hs y y.2).1 (hs y y.2).2])).2 fun y => ψ y
  obtain ⟨h, φ, r, -, h2⟩ := key c
  exact ⟨h, det' r hψ fun y => by rw [h2, hc]⟩

end ArtinSoluble.R.Iota
