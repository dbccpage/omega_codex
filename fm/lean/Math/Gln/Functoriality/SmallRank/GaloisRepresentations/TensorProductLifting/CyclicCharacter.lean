import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.KroneckerProduct
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InductiveStep
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.ChangeOfTypes
import Gln.Functoriality.SmallRank.Statements.TensorProductLifting.Defs
section

open scoped NumberField Pointwise Matrix
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World GaloisComparison

namespace TensorProductLifting
variable {m l : ℕ} [Fact l.Prime] {F F' E₀ : Fld} {σ : Fin m → G} {W : World m}

lemma Cyc.le (h : Cyc m F F' E₀ σ) : F ⊔ E₀ ≤ F' ⊔ E₀ := sup_le_sup_right h.sol.1 _
lemma Cyc.conjugation₂ (h : Cyc m F F' E₀ σ) (hE : ImaginaryQuadratic E₀) {a g : G} (ha : a ∈ Gal (F ⊔ E₀))
    (hg : g ∈ Gal (F' ⊔ E₀)) : a⁻¹ * g * a ∈ Gal (F' ⊔ E₀) := by
  obtain ⟨ξ, h1, h2, -⟩ := h.hom
  have a1 := Gal_sup_le_left ha
  have g1 : g ∈ Gal F := Gal_anti h.sol.1 (Gal_sup_le_left hg)
  refine mem_Gal_sup.2 ⟨(h2 _ (mul_mem (mul_mem (inv_mem a1) g1) a1)).1 ?_,
    hE.conj a (Gal_sup_le_right hg)⟩
  rw [h1 _ (mul_mem (inv_mem a1) g1) _ a1, h1 _ (inv_mem a1) _ g1, h1.inv a1,
    (h2 g g1).2 (Gal_sup_le_left hg)]; simp
lemma Cyc.mem_iff (h : Cyc m F F' E₀ σ) {g : G} (hg : g ∈ Gal (F' ⊔ E₀)) {i j : Fin m}
    (e : (σ i)⁻¹ * g * σ j ∈ Gal (F' ⊔ E₀)) : i = j := by
  obtain ⟨ξ, h1, h2, h3⟩ := h.hom
  have a1 := fun i => Gal_sup_le_left (h.mem i)
  have g1 : g ∈ Gal F := Gal_anti h.sol.1 (Gal_sup_le_left hg)
  have := (h2 _ (mul_mem (mul_mem (inv_mem (a1 i)) g1) (a1 j))).2 (Gal_sup_le_left e)
  rw [h1 _ (mul_mem (inv_mem (a1 i)) g1) _ (a1 j), h1 _ (inv_mem (a1 i)) _ g1, h1.inv (a1 i),
    (h2 g g1).2 (Gal_sup_le_left hg), mul_one, inv_mul_eq_one, h3, h3] at this
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (Multiplicative.ofAdd.injective this)
  rw [Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2] at this
  exact Fin.ext this
lemma Cyc.rep (h : Cyc m F F' E₀ σ) (hm : 0 < m) {g : G} (hg : g ∈ Gal (F ⊔ E₀)) :
    ∃ j, (σ j)⁻¹ * g ∈ Gal (F' ⊔ E₀) := by
  obtain ⟨ξ, h1, h2, h3⟩ := h.hom
  have : NeZero m := ⟨hm.ne'⟩
  let j : Fin m := ⟨(ξ g).toAdd.val, ZMod.val_lt _⟩
  have a1 := Gal_sup_le_left (h.mem j)
  have g1 := Gal_sup_le_left hg
  refine ⟨j, mem_Gal_sup.2 ⟨(h2 _ (mul_mem (inv_mem a1) g1)).1 ?_,
    mul_mem (inv_mem (Gal_sup_le_right (h.mem j))) (Gal_sup_le_right hg)⟩⟩
  rw [h1 _ (inv_mem a1) _ g1, h1.inv a1, h3]; simp [j]

noncomputable def cj {A : Type} (σ : Fin m → G) (θ : G → A) : Fin m → G → A := fun j g => θ ((σ j)⁻¹ * g * σ j)

lemma IsInd.diag {A : Type} [CommRing A] {θ : G → Aˣ} {w : Rep m A} (h : Cyc m F F' E₀ σ)
    (hE : ImaginaryQuadratic E₀) (hw : IsInd (F ⊔ E₀) (F' ⊔ E₀) σ θ w) {g : G} (hg : g ∈ Gal (F' ⊔ E₀)) :
    w g = dg (cj σ θ) g := by
  ext i j
  rw [hw g (Gal_anti h.le hg), diagonalCharacters_val₂, Matrix.diagonal_apply]
  by_cases e : i = j
  · subst e; simp [h.conjugation₂ hE (h.mem i) hg, cj]
  · rw [if_neg e, if_neg fun c => e (h.mem_iff hg c)]

noncomputable def rc (θ : G → (Ol l)ˣ) : G → (kl l)ˣ :=
  fun g => Units.map (IsLocalRing.residue (Ol l)).toMonoidHom (θ g)
lemma IsInd.red {L M : Fld} {θ : G → (Ol l)ˣ} {w : Rep m (Ol l)} (hw : IsInd L M σ θ w) :
    IsInd L M σ (rc θ) (red w) := fun g hg i j => by
  show IsLocalRing.residue _ ((w g).val i j) = _
  rw [hw g hg]; split_ifs <;> simp [rc]
lemma IsInd.ext {A : Type} [CommRing A] {L M : Fld} {θ θ' : G → Aˣ} {w w' : Rep m A}
    (hw : IsInd L M σ θ w) (hw' : IsInd L M σ θ' w') (e : ∀ g ∈ Gal M, θ g = θ' g) :
    ∀ g ∈ Gal L, w g = w' g := fun g hg => by
  ext i j
  rw [hw g hg, hw' g hg]; split_ifs with c
  exacts [by rw [e _ c], rfl]
lemma IsHom.rc {H : Subgroup G} {θ : G → (Ol l)ˣ} (h : IsHom H θ) : IsHom H (rc θ) :=
  fun a ha b hb => by simp only [TensorProductLifting.rc, h a ha b hb, map_mul]

lemma cont_of_ker {H : Subgroup G} {θ : G → (Ol l)ˣ} (h : IsHom H θ) {N : Fld}
    (hN : FiniteDimensional ℚ N) (h1 : ∀ g ∈ H, g ∈ Gal N → θ g = 1) :
    ContinuousOn (fun g => ((θ g : Ol l) : Ql l)) H := fun x hx => by
  refine (continuousWithinAt_const (b := ((θ x : Ol l) : Ql l))).congr_of_eventuallyEq ?_ rfl
  have : {g | x⁻¹ * g ∈ Gal N} ∈ nhds x :=
    ((isOpen_Gal N).preimage (continuous_const.mul continuous_id)).mem_nhds (by simp)
  filter_upwards [mem_nhdsWithin_of_mem_nhds this, self_mem_nhdsWithin] with g a b
  have c := mul_mem (inv_mem hx) b
  have := h x hx _ c
  rw [mul_inv_cancel_left, h1 _ c a, mul_one] at this
  rw [this]

lemma adjust (hT : Teich) (hm : 0 < m) (sc : Stable W.cris) (hF : TR F') (hE : ImaginaryQuadratic E₀)
    {θ₀ θ' : G → (Ol l)ˣ} (h₀ : Ch W F' E₀ θ₀) (h' : Ch W F' E₀ θ') :
    ∃ (θ : G → (Ol l)ˣ) (N : Fld), Ch W F' E₀ θ ∧ (∀ g ∈ Gal (F' ⊔ E₀), rc θ g = rc θ' g) ∧
      FiniteDimensional ℚ N ∧ ∀ g ∈ Gal N, θ g = θ₀ g := by
  obtain ⟨ω, hω⟩ := hT l
  have fM := fd_sup hF.1 hE.fd
  let j : Fin m := ⟨0, hm⟩
  have c₀ := isRep_diagonalCharacters_iff.1 h₀.rep j
  have c' := isRep_diagonalCharacters_iff.1 h'.rep j
  obtain ⟨N₀, f₀, k₀⟩ := exists_ker fM h₀.rep
  obtain ⟨N', f', k'⟩ := exists_ker fM h'.rep
  let κ : G → (Ol l)ˣ := fun g => ω (rc θ' g * (rc θ₀ g)⁻¹)
  have κ1 : ∀ g ∈ Gal (N₀ ⊔ N'), κ g = 1 := fun g hg => by
    have a := (k₀ g (Gal_sup_le_left hg)).2
    have b := (k' g (Gal_sup_le_right hg)).2
    simp only [red, map_diagonalCharacters, diagonalCharacters_eq_one_iff] at a b
    simp only [κ, rc, a j, b j]; simp
  have κh : IsHom (Gal (F' ⊔ E₀)) κ := fun a ha b hb => by
    simp only [κ, IsHom.rc c₀.1 a ha b hb, IsHom.rc c'.1 a ha b hb, ← map_mul]
    congr 1; rw [mul_inv, mul_mul_mul_comm]
  have e1 : ∀ g ∈ Gal (N₀ ⊔ N'), θ₀ g * κ g = θ₀ g := fun g hg => by rw [κ1 g hg, mul_one]
  refine ⟨fun g => θ₀ g * κ g, N₀ ⊔ N', ⟨isRep_diagonalCharacters_iff.2 fun _ => ⟨fun a ha b hb => ?_, ?_⟩,
    fun s hs hs' g hg => ?_, fun P a b => ?_⟩, fun g _ => ?_, fd_sup f₀ f', e1⟩
  · simp only [c₀.1 a ha b hb, κh a ha b hb]; rw [mul_mul_mul_comm]
  · exact (c₀.2.mul (cont_of_ker κh (fd_sup f₀ f') fun g _ => κ1 g)).congr fun g _ => by simp
  · have x := h₀.pol s hs hs' g hg
    have y := h'.pol s hs hs' g hg
    have z : θ₀ g * θ₀ (s * g * s⁻¹) = θ' g * θ' (s * g * s⁻¹) := Units.ext (Subtype.ext
      (mul_left_cancel₀ (pow_ne_zero (m * m - m) (eps_ne (l := l) g)) (by simpa using x.trans y.symm)))
    have u : κ g * κ (s * g * s⁻¹) = 1 := by
      simp only [κ, ← map_mul]
      rw [mul_mul_mul_comm, ← mul_inv]
      simp only [rc, ← map_mul, z]; simp
    have v : ((κ g : Ol l) : Ql l) * ((κ (s * g * s⁻¹) : Ol l) : Ql l) = 1 := by
      simpa using congrArg (fun t : (Ol l)ˣ => ((t : Ol l) : Ql l)) u
    simp only [Units.val_mul, MulMemClass.coe_mul]
    rw [mul_mul_mul_comm, v, mul_one, x]
  · obtain ⟨k, a1, a2, a3⟩ := h₀.alg P a b
    exact ⟨k ⊔ (N₀ ⊔ N'), a1.trans le_sup_left, fd_sup a2 (fd_sup f₀ f'), sc l _ _ P _ _ le_sup_left
      (fd_sup a2 (fd_sup f₀ f')) (Iso.gen (Iso.of_eq fun g hg =>
        diagonalCharacters_eq_iff.2 fun _ => (e1 g (Gal_sup_le_right hg.2)).symm)) a3⟩
  · have : rc κ g = rc θ' g * (rc θ₀ g)⁻¹ := Units.ext (hω _)
    show Units.map _ (θ₀ g * κ g) = _
    rw [map_mul]; show rc θ₀ g * rc κ g = _
    rw [this, mul_comm, inv_mul_cancel_right]

lemma ind_unr {X : Ext W} (T : LiftingLiteratureInputs W X) (hm : 0 < m) (h : Cyc m F F' E₀ σ) (hE : ImaginaryQuadratic E₀)
    {θ : G → (Ol l)ˣ} (hθ : Ch W F' E₀ θ) {w : Rep m (Ol l)}
    (hw : IsInd (F ⊔ E₀) (F' ⊔ E₀) σ θ w) : ∃ N : Fld, FiniteDimensional ℚ N ∧
      ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → ∀ g ∈ Ine P ⊓ Gal N, w g = 1 := by
  have fM := fd_sup h.tr.1 hE.fd
  obtain ⟨N, a, b⟩ := T.chr_fin l _ θ fM hθ.rep
  obtain ⟨N', f, c, d, -⟩ := exists_normal' (fd_sup fM a)
  refine ⟨N', f, fun P p q g hg => ?_⟩
  rw [hw.diag h hE (Gal_anti (le_sup_left.trans c) hg.2), diagonalCharacters_eq_one_iff]
  intro j
  have s : Same ⊥ P ((σ j)⁻¹ • P) := ⟨_, Gal_bot _, rfl⟩
  refine b ((σ j)⁻¹ • P) 
    (Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb (σ j)⁻¹)) (fun e => q (s.symm.nat e)) _
    ⟨mem_Ine_smul.2 (by simpa [mul_assoc] using hg.1), Gal_anti (le_sup_right.trans c) ?_⟩
  simpa using d (σ j)⁻¹ g hg.2

lemma adm_tens {r w : Rep m (Ol l)} (hr : Adm F E₀ r) (hw : IsRep (Gal (F ⊔ E₀)) w)
    (hp : Polar F E₀ (tens r w)) {N : Fld} (hN : FiniteDimensional ℚ N)
    (h : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → ∀ g ∈ Ine P ⊓ Gal N, w g = 1) :
    Adm F E₀ (tens r w) := by
  classical
  obtain ⟨B, hB⟩ := hr.2.2
  obtain ⟨n, hn⟩ := ram_bound hN
  refine ⟨IsRep.tens hr.1 hw, hp, insert l (B ∪ Finset.range (n + 1)), fun P a b g hg => ?_⟩
  obtain ⟨p, pp, pP⟩ := exists_prime_under P
  have : n < p := by_contra fun c => b p (by simp; omega) pp pP
  have x := hB P a (fun q hq => b q (by simp [hq])) g hg
  have y := h P a (b l (by simp) Fact.out) g ⟨hg.1, hn p pp this P a pP hg.1⟩
  rw [gen_tens]; simp only [TensorProductLifting.tens, x]; simp [gen, y, kroneckerGL_one₂]

lemma v_tower {X : Ext W} (T : LiftingLiteratureInputs W X) {ι} (hE : ImaginaryQuadratic E₀) (t : Relation.ReflTransGen SolStep F F')
    (hF' : TR F') {R : Rep (m * m) (Ol l)} (hR : Adm F E₀ R) (hi : Irr (Gal (F' ⊔ E₀)) (gen R)) :
    X.V.Auto F E₀ l ι R ↔ X.V.Auto F' E₀ l ι R := by
  induction t with
  | refl => rfl
  | tail a b ih =>
    have h1 := hF'.of_le b.1
    exact (ih h1 (hi.mono (Gal_anti (sup_le_sup_right b.1 _)))).trans
      (T.automorphy_descent_rank_sq _ _ _ l ι R h1 hF' hE b (hR.mono (tower_le a)) hi)

lemma big_normal {α : Type} (T : Finset α) (k : α → Fld) (hk : ∀ a ∈ T, FiniteDimensional ℚ (k a))
    {N : Fld} (hN : FiniteDimensional ℚ N) :
    ∃ N' : Fld, FiniteDimensional ℚ N' ∧ IsGaloisOverRat₂ N' ∧ N ≤ N' ∧ ∀ a ∈ T, k a ≤ N' := by
  classical
  induction T using Finset.induction_on with
  | empty => obtain ⟨N', a, b, c, -⟩ := exists_normal' hN; exact ⟨N', a, c, b, by simp⟩
  | insert x T _ ih =>
    obtain ⟨N₁, a, -, c, d⟩ := ih fun a h => hk a (by simp [h])
    obtain ⟨N', e, f, g, -⟩ := exists_normal' (fd_sup a (hk x (by simp)))
    refine ⟨N', e, g, c.trans (le_sup_left.trans f), fun y hy => ?_⟩
    rcases Finset.mem_insert.1 hy with rfl | hy
    exacts [le_sup_right.trans f, (d y hy).trans (le_sup_left.trans f)]
end TensorProductLifting
end
section

open scoped NumberField Pointwise Matrix
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World GaloisComparison

namespace TensorProductLifting
variable {m l : ℕ} [Fact l.Prime] {F F' E₀ : Fld} {σ : Fin m → G} {W : World m} {X : Ext W}

lemma ind_sim (T : LiftingLiteratureInputs W X) (h : Cyc m F F' E₀ σ) (hF : TR F) (hE : ImaginaryQuadratic E₀) {θ θ₀ : G → (Ol l)ˣ}
    {w : Rep m (Ol l)} (hw : IsInd (F ⊔ E₀) (F' ⊔ E₀) σ θ w) (rw' : IsRep (Gal (F ⊔ E₀)) w)
    {N : Fld} (fN : FiniteDimensional ℚ N) (e : ∀ g ∈ Gal N, θ g = θ₀ g) {P : Ideal Zb}
    (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) {χ : Fin m → G → (Ol l)ˣ}
    (c1 : IsRep (loc (F ⊔ E₀) P) (dg χ)) (c2 : W.cris l (F ⊔ E₀) P (dg χ))
    (c3 : ∀ j, ∀ g ∈ Ine P ⊓ Gal (F ⊔ E₀), θ₀ ((σ j)⁻¹ * g * σ j) = χ j g) :
    ∃ k, F ⊔ E₀ ≤ k ∧ FiniteDimensional ℚ k ∧ W.simB l k P w (dg χ) := by
  have fE := fd_sup hF.1 hE.fd
  obtain ⟨N₁, f₁, k₁⟩ := loc_ker c1
  obtain ⟨N₂, f₂, k₂⟩ := exists_ker fE rw'
  obtain ⟨k, fk, hk, nk, -⟩ := exists_normal'
    (fd_sup (fd_sup (fd_sup (fd_sup h.tr.1 hE.fd) fN) f₁) f₂)
  rw [sup_le_iff, sup_le_iff, sup_le_iff] at hk
  obtain ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩ := hk
  have a0 := h.le.trans a1
  have d : ∀ g ∈ loc k P, dg (cj σ θ) g = w g := fun g hg => (hw.diag h hE (Gal_anti a1 hg.2)).symm
  have r1 : IsRep (loc k P) (dg (cj σ θ)) :=
    IsRep.congr (rw'.mono (loc_le.trans (Gal_anti a0))) d
  have r2 := c1.mono (loc_mono (P := P) a0)
  have i : ∀ j, ∀ g ∈ Ine P ⊓ Gal k, cj σ θ j g = χ j g := fun j g hg => by
    rw [← c3 j g ⟨hg.1, Gal_anti a0 hg.2⟩]
    exact e _ (Gal_anti a2 (by simpa using nk (σ j)⁻¹ g hg.2))
  have c4 := T.cris_res l _ k P _ fE fk (loc_mono a0) c2
  refine ⟨k, a0, fk, T.sim_res l k k P _ _ _ _ fk fk le_rfl (Iso.of_eq d) (.refl _ _)
    (T.auxiliary_characterisation l k P _ _ fk hP r1 r2 i (fun g hg => ?_)
      (fun _ => ⟨T.cris_ine l k P _ _ fk hP hl r1 r2 i c4, c4⟩) fun c => (c hl).elim)⟩
  rw [k₁ g (loc_mono a0 hg) (Gal_anti a3 hg.2), ← (k₂ g (Gal_anti a4 hg.2)).2]
  simp only [red, d g hg]

lemma ind_sim' (T : LiftingLiteratureInputs W X) (h : Cyc m F F' E₀ σ) (hE : ImaginaryQuadratic E₀) {θ θ' : G → (Ol l)ˣ}
    {w w' : Rep m (Ol l)} (hw : IsInd (F ⊔ E₀) (F' ⊔ E₀) σ θ w) (hw' : IsInd (F ⊔ E₀) (F' ⊔ E₀) σ θ' w')
    (r : IsRep (Gal (F ⊔ E₀)) w) (r' : IsRep (Gal (F ⊔ E₀)) w')
    (e : ∀ g ∈ Gal (F ⊔ E₀), red w g = red w' g) {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∉ P)
    {k : Fld} (fk : FiniteDimensional ℚ k) (a1 : F' ⊔ E₀ ≤ k) (u : ∀ g ∈ Ine P ⊓ Gal k, w g = 1)
    (u' : ∀ g ∈ Ine P ⊓ Gal k, w' g = 1) : W.simB l k P w w' := by
  have a0 := h.le.trans a1
  have d : ∀ g ∈ Gal k, dg (cj σ θ) g = w g := fun g hg => (hw.diag h hE (Gal_anti a1 hg)).symm
  have d' : ∀ g ∈ Gal k, dg (cj σ θ') g = w' g := fun g hg => (hw'.diag h hE (Gal_anti a1 hg)).symm
  refine T.sim_res l k k P _ _ _ _ fk fk le_rfl (Iso.of_eq fun g hg => d g hg.2)
    (Iso.of_eq fun g hg => d' g hg.2) (T.auxiliary_characterisation l k P _ _ fk hP
      (IsRep.congr (r.mono (loc_le.trans (Gal_anti a0))) fun g hg => d g hg.2)
      (IsRep.congr (r'.mono (loc_le.trans (Gal_anti a0))) fun g hg => d' g hg.2)
      (fun j g hg => diagonalCharacters_eq_iff.1 (by rw [d g hg.2, d' g hg.2, u g hg, u' g hg]) j)
      (fun g hg => ?_) (fun c => (hl c).elim) fun _ g hg => by rw [d g hg.2, u g hg])
  have := e g (Gal_anti a0 hg.2)
  simpa only [red, d g hg.2, d' g hg.2] using this

lemma automorphic_of_local_congruence (T : LiftingLiteratureInputs W X) (hT : Tower) (hm : m.Prime) (h2 : m ≠ 2) (hF : TR F) (hE : ImaginaryQuadratic E₀) {ι}
    {R R₁ : Rep (m * m) (Ol l)} (aR : Adm F E₀ R) (aR₁ : Adm F E₀ R₁) (au : X.V.Auto F E₀ l ι R₁)
    (e : Iso (Gal (F ⊔ E₀)) (red R) (red R₁)) (ir : Irr (Gal (F ⊔ E₀) ⊓ Gal (cyc l)) (red R))
    (ad : Adequate (red R '' (Gal (F ⊔ E₀) ⊓ Gal (cyc l) : Subgroup G)))
    (s : ∀ P : Ideal Zb, P.IsMaximal → ((l : Zb) ∈ P ∨ (m : Zb) ∈ P) → ∃ (P' : Ideal Zb) (k : Fld), Same F P' P ∧
      FiniteDimensional ℚ k ∧ X.V.simB l k P' R R₁)
    {N : Fld} (fN : FiniteDimensional ℚ N) (u : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P →
      (m : Zb) ∉ P → ∀ g ∈ Ine P ⊓ Gal (F ⊔ E₀) ⊓ Gal N, gen R g = 1 ∧ gen R₁ g = 1) :
    X.V.Auto F E₀ l ι R := by
  classical
  have lp : l.Prime := Fact.out
  have fE := fd_sup hF.1 hE.fd
  obtain ⟨S, s1, -, s3⟩ := reps hF.1 (fun P => P.IsMaximal ∧ ((l : Zb) ∈ P ∨ (m : Zb) ∈ P)) {l, m}
    fun P ⟨a, b⟩ => ⟨a, fun o => b.elim (o l (by simp) lp) (o m (by simp) hm)⟩
  choose! p k p1 p2 p3 using s
  obtain ⟨N', f, n, a1, a2⟩ := big_normal S k (fun P a => p2 P (s1 P a).1 (s1 P a).2) (fd_sup fE fN)
  have i1 : Irr (Gal (F ⊔ E₀)) (red R) := ir.mono inf_le_left
  have sN : ∀ P : Ideal Zb, P.IsMaximal → ((l : Zb) ∈ P ∨ (m : Zb) ∈ P) → X.V.simB l N' P R R₁ :=
    fun P a b => by
      obtain ⟨Q, c, d⟩ := s3 P ⟨a, b⟩
      obtain ⟨x, y⟩ := s1 Q c
      exact T.same_simV F E₀ N' l _ _ _ _ hF hE f n (le_sup_left.trans a1) aR aR₁ i1 (i1.iso e)
        ((p1 Q x y).trans d) (T.sim_resV l _ _ _ _ _ _ _ (p2 Q x y) f (loc_mono (a2 Q c))
          (.refl _ _) (.refl _ _) (p3 Q x y))
  obtain ⟨b, hb⟩ := ram_bound f
  obtain ⟨N₀, f₀, -, k₀⟩ := exists_cut fE aR.1
  obtain ⟨F₃, t, tr, dj, sp, -⟩ := hT F E₀ N' N₀ (upTo (b + l + m)) ∅ hF hE f f₀
    (fun p a => (mem_upTo.1 a).2) (by simp)
  have le := tower_le t
  have l3 : F ⊔ E₀ ≤ F₃ ⊔ E₀ := sup_le_sup_right le _
  have f3 := fd_sup tr.1 hE.fd
  have im := img_eq le dj aR.1.1.red k₀
  have i3 := irr_img im ir
  have e3 := e.mono (Gal_anti l3)
  have g3 : Irr (Gal (F₃ ⊔ E₀)) (red R) := i3.mono inf_le_left
  refine (v_tower T hE t tr aR (irr_gen g3)).2 (T.tho17 F₃ E₀ l ι R R₁
    ((hm.odd_of_ne_two h2).mul (hm.odd_of_ne_two h2)) tr hE (aR.mono le) (aR₁.mono le)
    ((v_tower T hE t tr aR₁ (irr_gen (g3.iso e3))).1 au) e3 i3 (im ▸ ad) fun P a => ?_)
  by_cases c : (l : Zb) ∈ P ∨ (m : Zb) ∈ P
  · refine T.sim_resV l _ _ _ _ _ _ _ f f3 (fun g hg => ⟨hg.1, sp P a (fun o => ?_)
      ⟨hg.1, Gal_sup_le_left hg.2⟩⟩) (.refl _ _) (.refl _ _) (sN P a c)
    exact c.elim (o l (mem_upTo.2 ⟨by omega, lp⟩) lp) (o m (mem_upTo.2 ⟨by omega, hm⟩) hm)
  · push Not at c
    have : ∀ g ∈ Ine P ⊓ Gal (F₃ ⊔ E₀), gen R g = 1 ∧ gen R₁ g = 1 := fun g hg => by
      refine u P a c.1 c.2 g ⟨⟨hg.1, Gal_anti l3 hg.2⟩, Gal_anti (le_sup_right.trans a1) ?_⟩
      obtain ⟨q, qp, qP⟩ := exists_prime_under P
      by_cases x : b < q
      · exact hb q qp x P a qP hg.1
      · exact sp P a (fun o => o q (mem_upTo.2 ⟨by omega, qp⟩) qp qP)
          ⟨Ine_le_Dec P hg.1, Gal_sup_le_left hg.2⟩
    exact T.sim_unrV l _ P _ _ f3 a c.1 (aR.1.mono (loc_le.trans (Gal_anti l3)))
      (aR₁.1.mono (loc_le.trans (Gal_anti l3))) (e3.mono loc_le) (fun g hg => (this g hg).1)
      fun g hg => (this g hg).2

def lam (m : ℕ) : Fin m → ℤ := fun j => m * (((m - 1) / 2 : ℕ) - j.val)

lemma lam_inj (e e' : Equiv.Perm (Fin m)) : Function.Injective fun x : Fin m × Fin m =>
    lam m (e x.1) + ((m : ℤ) - 1 - (e x.1).val) + ((e' x.2).val : ℤ) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [lam] at h
  have h1 := (e' b).2; have h2 := (e' d).2
  have : ((e a).val : ℤ) = (e c).val := by
    by_contra x
    rcases lt_or_gt_of_ne x with x | x <;> nlinarith
  have h3 : e a = e c := Fin.ext (by exact_mod_cast this)
  rw [this] at h
  have h4 : e' b = e' d := Fin.ext (by omega)
  rw [e.injective h3, e'.injective h4]
end TensorProductLifting
end
section

open scoped NumberField Pointwise Matrix
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World GaloisComparison

namespace TensorProductLifting
variable {m l : ℕ} [Fact l.Prime] {F E₀ : Fld} {W : World m} {X : Ext W}

theorem core (T : LiftingLiteratureInputs W X) (Pr : W.AutomorphyTheorems) (sc : Stable W.cris) (ch : Chebotarev) (hT : Tower)
    (hC : CycEx) (hω : Teich) (hI : IndEx) (hW : InducedCharacterAbsIrreducible) (hA : AdequateIrreducibleImage) (hm : m.Prime) (h2 : m ≠ 2)
    (hl : l ≠ m) (hF : TR F) (hE : ImaginaryQuadratic E₀) {ι} {r r₁ : Rep m (Ol l)} (ar : Adm F E₀ r)
    (ar₁ : Adm F E₀ r₁) (au : W.Auto F E₀ l ι r₁) (e : Iso (Gal (F ⊔ E₀)) (red r) (red r₁))
    (bg : Big (red r '' (Gal (F ⊔ E₀) ⊓ Gal (cyc l) : Subgroup G)))
    (ir : Irr (Gal (F ⊔ E₀) ⊓ Gal (cyc l)) (red r))
    (sl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → SplitAt P F E₀ ∧ IsCrystallineDiagonalizable W l (F ⊔ E₀) P r ∧
      IsCrystallineDiagonalizable W l (F ⊔ E₀) P r₁ ∧ W.eta l (F ⊔ E₀) P r ∧ ∀ χ, W.simB l (F ⊔ E₀) P r₁ (dg χ) →
      ∀ g ∈ Dec P, ∃ e : Equiv.Perm (Fin m), ∀ j,
        X.hw l P (χ j) g = lam m (e j) + ((m : ℤ) - 1 - (e j).val))
    (sm : ∀ P : Ideal Zb, P.IsMaximal → (m : Zb) ∈ P → ∃ k : Fld, FiniteDimensional ℚ k ∧ W.simB l k P r r₁)
    (su : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → (m : Zb) ∉ P →
      Unram (F ⊔ E₀) P (gen r) ∧ Unram (F ⊔ E₀) P (gen r₁)) : W.Auto F E₀ l ι r := by
  classical
  have lp : l.Prime := Fact.out
  have om := hm.odd_of_ne_two h2
  have fE := fd_sup hF.1 hE.fd
  obtain ⟨N₀, f₀, n₀, k₀⟩ := exists_cut fE ar.1
  obtain ⟨F', σ, cy, σ0, spl⟩ := hC m F E₀ N₀ {l} hm h2 hF hE f₀ n₀
  have fM := fd_sup cy.tr.1 hE.fd
  obtain ⟨s, ls, sp⟩ := Nat.exists_infinite_primes (l + 1)
  have := nf ⊥
  have := fd_sup fM (fd_sup (fd_cyc sp.pos) (fd_cyc lp.pos))
  obtain ⟨u, um, uB, uS, -⟩ := exists_t ch (k := ⊥) (N := F' ⊔ E₀ ⊔ (cyc s ⊔ cyc l)) bot_le {l, s}
    (by simp [lp, sp]) 0
  have uD : Dec u ≤ Gal (F' ⊔ E₀ ⊔ (cyc s ⊔ cyc l)) := fun g hg => uS ⟨hg, Gal_bot g⟩
  have lu : (l : Zb) ∉ u := uB l (by simp)
  obtain ⟨ψ, ψ1, x, x1, x2⟩ := T.tame l s u sp (by omega) um (uB s (by simp))
    (uD.trans (Gal_sup_le_right.trans Gal_sup_le_left))
  let j₀ : Fin m := ⟨0, hm.pos⟩
  obtain ⟨S, s1, s2, s3⟩ := reps hF.1 (fun P => P.IsMaximal ∧ (l : Zb) ∈ P) {l}
    fun P ⟨a, b⟩ => ⟨a, fun o => o l (by simp) lp b⟩
  choose! sl0 sl1 sl2 sl3 sl4 using sl
  simp only [IsCrystallineDiagonalizable] at sl1 sl2
  choose! χ χ1 χ2 χ3 using sl1
  choose! χ' χ'1 χ'2 χ'3 using sl2
  have one : IsCh (l := l) (loc (F ⊔ E₀) u) 1 := ⟨fun _ _ _ _ => by simp, continuousOn_const⟩
  have mk : ∀ (a : Fin m → G → (Ol l)ˣ) (b : Ideal Zb → Fin m → G → (Ol l)ˣ),
      IsRep (loc (F ⊔ E₀) u) (dg a) → (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
        IsRep (loc (F ⊔ E₀) P) (dg (b P)) ∧ W.cris l (F ⊔ E₀) P (dg (b P))) →
      ∃ θ, Ch W F' E₀ θ ∧ (∀ j, θ ((σ j)⁻¹ * x * σ j) = a j x) ∧ ∀ P ∈ S, ∀ j,
        ∀ g ∈ Ine P ⊓ Gal (F ⊔ E₀), θ ((σ j)⁻¹ * g * σ j) = b P j g := fun a b ha hb => by
    have ne : ∀ P ∈ S, P ≠ u := fun P c d => lu (d ▸ (s1 P c).2)
    obtain ⟨θ, c, d⟩ := T.a25 F F' E₀ σ l (insert u S) (fun P => if P = u then a else b P) om hF hE cy
      (fun P hP => by
        rcases Finset.mem_insert.1 hP with rfl | hP
        · exact ⟨um, fun g hg => Gal_sup_le_left (uD hg.1)⟩
        · obtain ⟨y, z⟩ := s1 P hP
          exact ⟨y, fun g hg => mem_Gal_sup.2 ⟨spl P y (fun o => o l (by simp) lp z) hg, sl0 P y z hg⟩⟩)
      (fun P hP P' hP' q => by
        rcases Finset.mem_insert.1 hP with a | a <;> rcases Finset.mem_insert.1 hP' with b | b
        exacts [a.trans b.symm, (lu (a ▸ q.symm.nat (s1 _ b).2)).elim,
          (lu (b ▸ q.nat (s1 _ a).2)).elim, s2 P a P' b q])
      (fun P y z => (s3 P ⟨y, z⟩).imp fun P' q => ⟨by simp [q.1], q.2⟩)
      (fun P hP => by
        rcases Finset.mem_insert.1 hP with rfl | hP
        · exact ⟨by simpa using ha, fun c => (lu c).elim⟩
        · simp only [if_neg (ne P hP)]
          exact ⟨(hb P (s1 P hP).1 (s1 P hP).2).1, fun _ => (hb P (s1 P hP).1 (s1 P hP).2).2⟩)
    refine ⟨θ, c, fun j => ?_, fun P hP j g hg => ?_⟩
    · simpa using d u (by simp) j x
        ⟨x1, Gal_anti cy.le (Gal_sup_le_left (uD (Ine_le_Dec u x1)))⟩
    · simpa [ne P hP] using d P (by simp [hP]) j g hg
  obtain ⟨θ₀, c₀, -, d₀⟩ := mk (fun _ => 1) χ' (isRep_diagonalCharacters_iff.2 fun _ => one) fun P a b => ⟨χ'1 P a b, χ'2 P a b⟩
  obtain ⟨θ', c', u', d'⟩ := mk (fun j => if j = j₀ then ψ else 1) χ (isRep_diagonalCharacters_iff.2 fun j => by
    split_ifs
    exacts [isRep_diagonalCharacters_iff.1 (ψ1.mono inf_le_left) j₀, one]) fun P a b => ⟨χ1 P a b, χ2 P a b⟩
  obtain ⟨θ, N, c, eθ, fN, eN⟩ := adjust hω hm.pos sc cy.tr hE c₀ c'
  obtain ⟨w, w1, w2, w3⟩ := hI m W l F F' E₀ σ θ om hF hE cy c
  obtain ⟨w', w1', w2', w3'⟩ := hI m W l F F' E₀ σ θ' om hF hE cy c'
  have ew := w1.red.ext w1'.red eθ
  obtain ⟨N₁, f₁, k₁⟩ := ind_unr T hm.pos cy hE c w1
  obtain ⟨N₂, f₂, k₂⟩ := ind_unr T hm.pos cy hE c' w1'
  have aR := adm_tens ar w2 (w3 r ar.2.1) f₁ k₁
  have aR₁ := adm_tens ar₁ w2' (w3' r₁ ar₁.2.1) f₂ k₂
  have xD := uD (Ine_le_Dec u x1)
  have xM := Gal_sup_le_left xD
  obtain ⟨iw, uw⟩ := hW m l F F' E₀ σ (rc θ) (red w) (Gal (F ⊔ E₀) ⊓ Gal (cyc l)) x j₀ hm hl hE cy
    (IsHom.rc (isRep_diagonalCharacters_iff.1 c.rep j₀).1) w2.1.red w1.red inf_le_left
    (fun j => ⟨cy.mem j, (k₀ _ (σ0 j)).2.1⟩)
    ((fin_img fE w2).subset (Set.image_mono fun g hg => hg.1))
    ⟨Gal_anti cy.le xM, Gal_sup_le_right (Gal_sup_le_right xD)⟩ xM fun j => by
      rw [eθ _ (cy.conjugation₂ hE (cy.mem j) xM), rc, u' j]
      split_ifs with q
      · simpa [q, Units.ext_iff] using x2
      · simp [q]
  obtain ⟨iR, adR⟩ := hA m l _ (red r) (red w) hm h2 hl (ar.1.1.red.mono inf_le_left)
    (w2.1.red.mono inf_le_left) bg iw uw
  rw [← red_tens] at iR adR
  have eR : Iso (Gal (F ⊔ E₀)) (red (tens r w)) (red (tens r₁ w')) := by
    rw [red_tens, red_tens]; exact Iso.tens e (Iso.of_eq ew)
  have iE : Irr (Gal (F ⊔ E₀)) (red (tens r w)) := iR.mono inf_le_left
  have iM : Irr (Gal (F' ⊔ E₀)) (red r) := (ir.mono inf_le_left).of_im fun g hg => by
    obtain ⟨j, hj⟩ := cy.rep hm.pos hg
    refine ⟨_, hj, ?_⟩
    have := ar.1.1.red _ (cy.mem j) _ (Gal_anti cy.le hj)
    rw [(k₀ _ (σ0 j)).2.2, one_mul, mul_inv_cancel_left] at this
    exact this.symm
  have iM₁ := iM.iso (e.mono (Gal_anti cy.le))
  have atl : ∀ P ∈ S, ∃ k, F ⊔ E₀ ≤ k ∧ FiniteDimensional ℚ k ∧
      X.V.simB l k P (tens r₁ w') (tens (dg (χ' P)) (dg (χ P))) ∧
      X.V.simB l k P (tens r w) (tens r₁ w') := fun P hP => by
    obtain ⟨a, b⟩ := s1 P hP
    obtain ⟨k, y1, y2, y3⟩ := ind_sim T cy hF hE w1 w2 fN eN a b (χ'1 P a b) (χ'2 P a b) (d₀ P hP)
    obtain ⟨k', z1, z2, z3⟩ := ind_sim T cy hF hE w1' w2' fN (fun _ _ => rfl) a b (χ1 P a b)
      (χ2 P a b) (d' P hP)
    have f := fd_sup y2 z2
    have res : ∀ {k₀ : Fld} {ρ ρ'}, FiniteDimensional ℚ k₀ → k₀ ≤ k ⊔ k' → W.simB l k₀ P ρ ρ' →
        W.simB l (k ⊔ k') P ρ ρ' := fun p q =>
      T.sim_res l _ _ P _ _ _ _ p f (loc_mono q) (.refl _ _) (.refl _ _)
    have t1 := res fE (y1.trans le_sup_left) (χ3 P a b)
    have t2 := res fE (y1.trans le_sup_left) (χ'3 P a b)
    have t3 := res y2 le_sup_left y3
    have t4 := res z2 le_sup_right z3
    exact ⟨_, y1.trans le_sup_left, f, T.sim_tens l _ P _ _ _ _ t2 t4,
      T.sim_transV l _ P _ _ _ b (T.sim_tens l _ P _ _ _ _ t1 t3)
        (T.sim_resV l _ _ P _ _ _ _ f f le_rfl (iso_swap _ _) (.refl _ _)
          (T.sim_tens l _ P _ _ _ _ (T.sim_symm l _ P _ _ t2) (T.sim_symm l _ P _ _ t4)))⟩
  have le := cy.sol.1
  have au₁ : X.V.Auto F E₀ l ι (tens r₁ w') := T.ai F F' E₀ σ l ι r₁ w' θ' hm h2 hF hE cy ar₁ c' w1'
    (irr_gen (iE.iso eR)) ((T.b221 F' E₀ l ι r₁ θ' cy.tr hE (ar₁.mono le) (irr_gen iM₁) c').2
      ((Pr.bc222 F F' E₀ l ι r₁ hF cy.tr hE cy.sol ar₁ (irr_gen iM₁)).1 au)) fun P a b => by
      obtain ⟨P', p, q⟩ := s3 P ⟨a, b⟩
      obtain ⟨k, y1, y2, y3, -⟩ := atl P' p
      obtain ⟨a', b'⟩ := s1 P' p
      refine ⟨P', k, _, _, a', q, y1, y2, (χ'1 P' a' b').mono (loc_mono y1),
        (χ1 P' a' b').mono (loc_mono y1), T.cris_res l _ _ P' _ fE y2 (loc_mono y1) (χ'2 P' a' b'),
        T.cris_res l _ _ P' _ fE y2 (loc_mono y1) (χ2 P' a' b'), y3, fun g hg => ?_⟩
      obtain ⟨e1, h1⟩ := sl4 P' a' b' _ (χ'3 P' a' b') g hg
      obtain ⟨e2, h2⟩ := T.hodgeTateWeights_eq_consecutive l _ P' r _ fE a' b' (sl3 P' a' b') (χ3 P' a' b') g hg
      simpa only [h1, h2] using lam_inj e1 e2
  have auR := automorphic_of_local_congruence T hT hm h2 hF hE aR aR₁ au₁ eR iR adR (fun P a b => by
    by_cases q : (l : Zb) ∈ P
    · obtain ⟨P', p, q⟩ := s3 P ⟨a, q⟩
      obtain ⟨k, -, y2, -, y3⟩ := atl P' p
      exact ⟨P', k, q, y2, y3⟩
    · obtain ⟨k, y1, y2⟩ := sm P a (b.resolve_left q)
      have f := fd_sup y1 (fd_sup fM (fd_sup f₁ f₂))
      exact ⟨P, _, .refl _ _, f, T.sim_tens l _ P _ _ _ _
        (T.sim_res l _ _ P _ _ _ _ y1 f (loc_mono le_sup_left) (.refl _ _) (.refl _ _) y2)
        (ind_sim' T cy hE w1 w1' w2 w2' ew a q f (le_sup_left.trans le_sup_right)
          (fun g hg => k₁ P a q g ⟨hg.1, Gal_sup_le_left (Gal_sup_le_right (Gal_sup_le_right hg.2))⟩)
          fun g hg => k₂ P a q g ⟨hg.1, Gal_sup_le_right (Gal_sup_le_right (Gal_sup_le_right hg.2))⟩)⟩)
    (fd_sup f₁ f₂) fun P a b b' g hg => by
      have y := k₁ P a b g ⟨hg.1.1, Gal_sup_le_left hg.2⟩
      have z := k₂ P a b g ⟨hg.1.1, Gal_sup_le_right hg.2⟩
      simp only [gen_tens, TensorProductLifting.tens, (su P a b b').1 g hg.1, (su P a b b').2 g hg.1]
      simp [gen, y, z, kroneckerGL_one₂]
  exact (Pr.bc222 F F' E₀ l ι r hF cy.tr hE cy.sol ar (irr_gen iM)).2
    ((T.b221 F' E₀ l ι r θ cy.tr hE (ar.mono le) (irr_gen iM) c).1
      (T.b224 F F' E₀ σ l ι r w θ hF hE cy ar (irr_gen iM) c w1 (irr_gen iE) auR))
end TensorProductLifting
end
section

open scoped NumberField Pointwise
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement

namespace TensorProductLifting

theorem cycEx (hC : Chebotarev) (hPT : PoitouTate) : CycEx := by
  classical
  intro r k E₀ N₀ B₀ hr _ hk hE hN₀ _
  have := hk.1
  have := nf k
  have : NeZero r := ⟨hr.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb r
  have := fd_adjoin ζ
  obtain ⟨N, fN, hNl, nN⟩ := @exists_normal (k ⊔ E₀ ⊔ N₀ ⊔ IntermediateField.adjoin ℚ {ζ})
    (fd_sup (fd_sup (fd_sup hk.1 hE.fd) hN₀) this)
  simp only [sup_le_iff] at hNl
  obtain ⟨⟨⟨l1, l2⟩, l3⟩, l4⟩ := hNl
  have hN : GalOver k N := IsGaloisOverRat₂.over nN l1
  obtain ⟨n, hn⟩ := ram_bound fN
  set B := insert r (B₀.filter Nat.Prime) with hBd
  have hB : ∀ p ∈ B, p.Prime := by simp [hBd, hr]
  have hrB : r ∈ B := by simp [hBd]
  obtain ⟨Q₀, q1, q2, q3, -⟩ := exists_t hC l1 (B ∪ upTo n)
    (fun p a => (Finset.mem_union.1 a).elim (hB p) fun b => (mem_upTo.1 b).2) 0
  obtain ⟨p₀, pp, pQ⟩ := exists_prime_under Q₀
  have pB : p₀ ∉ B := fun a => q2 _ (Finset.mem_union_left _ a) pQ
  have pU : UnramIn p₀ N := hn p₀ pp (by_contra fun a =>
    q2 _ (Finset.mem_union_right _ (mem_upTo.2 ⟨by omega, pp⟩)) pQ)
  have hBR : ∀ p ∈ insert p₀ B, p.Prime := fun p hp => (Finset.mem_insert.1 hp).elim (· ▸ pp) (hB p)
  obtain ⟨S, hS⟩ := exists_places k (insert p₀ B) hBR
  obtain ⟨U, hU⟩ := vFinite k r hr.pos S
  choose y hy using fun u : kˣ => IsAlgClosed.exists_pow_nat_eq ((u : k) : Qb) hr.pos
  choose Q hQ hQB hQs hQy using fun u : kˣ => exists_t hC hN.1 (insert p₀ B) hBR (y u)
  have hplc : ∀ (P : Ideal Zb) [P.IsMaximal] (p : ℕ), (p : 𝓞 k) ∈ (placeUnderMaximalIdeal₃ k P).asIdeal ↔ (p : Zb) ∈ P :=
    fun P _ p => nat_mem_under k P p
  let T := U.image fun u => placeUnderMaximalIdeal₃ k (Q u)
  have hST : Disjoint S T := Finset.disjoint_left.2 fun v hv hT => by
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hT
    obtain ⟨p, hp, h⟩ := (hS _).1 hv
    exact hQB u p hp ((hplc _ _).1 h)
  obtain ⟨ξ, ho, hre, hun, hfr⟩ := criterion_of_PT hPT k r hr S T hST
    (fun v hv => (hS v).2 ⟨r, Finset.mem_insert_of_mem hrB, hv⟩)
    (fun v => if (p₀ : 𝓞 k) ∈ v.asIdeal then 1 else 0) (by
      intro u hu hT
      obtain ⟨u₀, hu₀, b, rfl⟩ := hU u hu
      have hyN : y u₀ ∈ N := by
        by_contra hc
        obtain ⟨φ, hφ, hne⟩ := hQy u₀ hc
        obtain ⟨z, hz⟩ := hT _ (Finset.mem_image_of_mem _ hu₀)
        refine hne (fix_of_loc (hQB u₀ r (Finset.mem_insert_of_mem hrB)) u₀
          (z / CharactersWithLocalConditions.loc _ b) ?_ (hy u₀) hφ.2 hφ.1 fun e he => NumberField.RingOfIntegers.ext ?_)
        · rw [div_pow, ← hz, map_mul, map_pow, mul_div_cancel_right]
        · exact fix_mu hr hζ (mem_Gal_adjoin.1 (Gal_anti l4 (hQs u₀ hφ)))
            (congrArg (fun x : Zb => (x : Qb)) he)
      refine Finset.sum_eq_zero fun v _ => ?_
      split_ifs with hv
      · obtain ⟨P, hP, rfl⟩ := CharactersWithLocalConditions.exists_over v
        rw [hplc] at hv
        rw [one_mul, ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact dvd_ord hN (fun g hg => pU P hP hv hg.1) _ (y := y u₀ * ((b : k) : Qb))
          (mul_mem hyN (hN.1 (b : k).2)) (by rw [mul_pow, hy]; simp)
      · simp)
  obtain ⟨k', hs, hk', hm⟩ := cut_field hk.2 ξ ho hre
  have := hs.2.1
  have hI : ∀ (P : Ideal Zb) [P.IsMaximal], placeUnderMaximalIdeal₃ k P ∉ T → Ine P ⊓ Gal k ≤ Gal k' :=
    fun P hP h g hg => (hm ⟨g, hg.2⟩).2 (hun _ h P hP rfl ⟨g, hg.2⟩ hg.1)
  have hSm : ∀ (P : Ideal Zb) [P.IsMaximal], ∀ p ∈ insert p₀ B, (p : Zb) ∈ P → placeUnderMaximalIdeal₃ k P ∈ S :=
    fun P _ p hp h => (hS _).2 ⟨p, hp, (hplc _ _).2 h⟩
  obtain ⟨φ₀, hφ₀⟩ := exists_frob k Q₀
  have φN : φ₀ ∈ Gal N := q3 ⟨frob_Dec hφ₀, hφ₀.1⟩
  have h0 := hfr _ (hSm Q₀ p₀ (by simp) pQ) Q₀ q1 rfl ⟨φ₀, hφ₀.1⟩ hφ₀
  rw [if_pos ((hplc _ _).2 pQ)] at h0
  refine ⟨k', fun j => φ₀ ^ j.val, ⟨hs, ⟨this, hk'⟩,
    fun j => pow_mem (Gal_anti (sup_le l1 l2) φN) _,
    fun g => if h : g ∈ Gal k then ξ ⟨g, h⟩ else 1, fun a ha b hb => ?_, fun g hg => ?_,
    fun j => ?_⟩, fun j => pow_mem (Gal_anti l3 φN) _, fun P hP hb g hg => ?_⟩
  · simp only [dif_pos ha, dif_pos hb, dif_pos (mul_mem ha hb), ← map_mul]; rfl
  · simp only [dif_pos hg]; exact (hm ⟨g, hg⟩).symm
  · simp only [dif_pos (pow_mem hφ₀.1 j.val)]
    have : (⟨φ₀ ^ j.val, pow_mem hφ₀.1 j.val⟩ : Gal k) = ⟨φ₀, hφ₀.1⟩ ^ j.val := rfl
    rw [this, map_pow, h0, ← ofAdd_nsmul, nsmul_one]
  · simp only [Off, not_forall, not_not] at hb
    obtain ⟨p, a, b, h⟩ := hb
    have hp : p ∈ B := by simp [hBd, a, b]
    have h1 := hSm P p (Finset.mem_insert_of_mem hp) h
    obtain ⟨φ, hφ⟩ := exists_frob k P
    obtain ⟨j, i, hi, m, hm', rfl⟩ := CharactersWithLocalConditions.cyc k' hs.1 hφ hg.2 hg.1
    have h2 := hfr _ h1 P hP rfl ⟨φ, hφ.1⟩ hφ
    rw [if_neg (fun h' => pB (prime_unique hP.ne_top b pp h ((hplc _ _).1 h') ▸ hp))] at h2
    exact mul_mem (mul_mem (pow_mem ((hm ⟨φ, hφ.1⟩).2 h2) j)
      (hI P (Finset.disjoint_left.1 hST h1) hi)) hm'

end TensorProductLifting
end
