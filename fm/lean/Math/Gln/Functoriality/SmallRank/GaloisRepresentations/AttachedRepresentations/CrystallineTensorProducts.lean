import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.BinetCauchy
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.TameRelation
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Main
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge

namespace PolarisedDeformation.kf
noncomputable section
section
variable {m n : ℕ} {A B : Type} [CommRing A] [CommRing B] {H : Subgroup G}

theorem tensorRep_val_eq_kronecker₂ (r : Rep m A) (w : Rep n A) (g : G) : (tn r w g).val = W.kr (r g).val (w g).val := rfl

theorem generalLinearGroup_map_tensorRep (f : A →+* B) (r : Rep m A) (w : Rep n A) (g : G) :
    Matrix.GeneralLinearGroup.map f (tn r w g) =
      tn (fun g => Matrix.GeneralLinearGroup.map f (r g)) (fun g => Matrix.GeneralLinearGroup.map f (w g)) g :=
  Units.ext (by show (tn r w g).val.map f = _; rw [tensorRep_val_eq_kronecker₂, W.finKronecker_map]; rfl)

theorem isHom_tensorRep {r : Rep m A} {w : Rep n A} (h : IsHom H r) (h' : IsHom H w) : IsHom H (tn r w) :=
  fun a ha b hb => Units.ext (by
    rw [Units.val_mul, tensorRep_val_eq_kronecker₂, tensorRep_val_eq_kronecker₂, tensorRep_val_eq_kronecker₂, h a ha b hb, h' a ha b hb, Units.val_mul, Units.val_mul,
      W.finKronecker_mul₃])
end

section
variable {l m n : ℕ} [Fact l.Prime] {H : Subgroup G}
theorem generic_tensorRep (r : Rep m (Ol l)) (w : Rep n (Ol l)) : gen (tn r w) = tn (gen r) (gen w) :=
  funext fun g => generalLinearGroup_map_tensorRep _ r w g
theorem reduction_tensorRep (r : Rep m (Ol l)) (w : Rep n (Ol l)) : red (tn r w) = tn (red r) (red w) :=
  funext fun g => generalLinearGroup_map_tensorRep _ r w g

theorem isRep_tensorRep_of_isRep {r : Rep m (Ol l)} {w : Rep n (Ol l)} (h : IsRep H r) (h' : IsRep H w) :
    IsRep H (tn r w) := by
  refine ⟨isHom_tensorRep h.1 h'.1, ?_⟩
  rw [generic_tensorRep]
  refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
  exact (continuousOn_pi.1 (continuousOn_pi.1 h.2 _) _).mul
    (continuousOn_pi.1 (continuousOn_pi.1 h'.2 _) _)

theorem localPullback_tensorRep_val (j : Qb →+* Ql l) (r : Rep m (Ol l)) (w : Rep n (Ol l)) (g : Γ l) :
    (localPullbackRep j (tn r w) g).val = W.kr (localPullbackRep j r g).val (localPullbackRep j w g).val := by
  simp only [localPullbackRep, generic_tensorRep, tensorRep_val_eq_kronecker₂]

variable {k : Fld} {P : Ideal Zb} {σ : Rep m (Ol l)} {w : Rep n (Ol l)}
theorem crystalline_tensorRep (hσ : D.cris m l k P σ) (hw : D.cris n l k P w) : D.cris (m * n) l k P (tn σ w) :=
  ⟨⟨hσ.1.1, hσ.1.2.1, hσ.1.2.2.1, isRep_tensorRep_of_isRep hσ.1.2.2.2 hw.1.2.2.2⟩, fun j hj =>
    ((local_admissibility_laws l).tens m n _ _ _ _ fun g _ => localPullback_tensorRep_val j σ w g).1 (hσ.2 j hj) (hw.2 j hj)⟩

theorem deRham_tensor {h h' : LocalLiftingRing.HodgeTateWeightFamily l} (hσ : D.dR m l k P σ h) (hw : D.dR n l k P w h') :
    D.dR (m * n) l k P (tn σ w) fun j => multisetSumset (h j) (h' j) :=
  ⟨⟨hσ.1.1, hσ.1.2.1, hσ.1.2.2.1, isRep_tensorRep_of_isRep hσ.1.2.2.2 hw.1.2.2.2⟩, fun j hj => by
    have L := (local_admissibility_laws l).tens m n (localGaloisComap j k P) _ _ _ fun g _ => localPullback_tensorRep_val j σ w g
    exact ⟨L.2.1 (hσ.2 j hj).1 (hw.2 j hj).1, (L.2.2 ((local_admissibility_laws l).hodgeTateOfDeRham _ _ _ (hσ.2 j hj).1)
      ((local_admissibility_laws l).hodgeTateOfDeRham _ _ _ (hw.2 j hj).1)).2 1 _ _ (hσ.2 j hj).2 (hw.2 j hj).2⟩⟩

theorem cris_left (hτ : D.cris (m * n) l k P (tn σ w)) (hn : 0 < n) (hw : D.cris n l k P w)
    (hσ : IsRep (loc k P) σ) : D.cris m l k P σ :=
  ⟨⟨hτ.1.1, hτ.1.2.1, hτ.1.2.2.1, hσ⟩, fun j hj => by
    have hr := ((trans l).rep m P j k σ hj hτ.1.1).1 hσ
    exact ⟨hr, W.cris_T.2 (admissible_left_of_kronecker (W.inv_int_T hr.1) ⟨0, hn⟩ (fun g _ => localPullback_tensorRep_val j σ w g)
      (W.ad (W.cris_T.1 (hτ.2 j hj).2)) (W.ad (W.cris_T.1 (hw.2 j hj).2))).adm⟩⟩

theorem cris_right (hτ : D.cris (m * n) l k P (tn σ w)) (hm : 0 < m) (hσ : D.cris m l k P σ)
    (hw : IsRep (loc k P) w) : D.cris n l k P w :=
  ⟨⟨hτ.1.1, hτ.1.2.1, hτ.1.2.2.1, hw⟩, fun j hj => by
    have hr := ((trans l).rep n P j k w hj hτ.1.1).1 hw
    exact ⟨hr, W.cris_T.2 (admissible_right_of_kronecker (W.inv_int_T hr.1) ⟨0, hm⟩ (fun g _ => localPullback_tensorRep_val j σ w g)
      (W.ad (W.cris_T.1 (hτ.2 j hj).2)) (W.ad (W.cris_T.1 (hσ.2 j hj).2))).adm⟩⟩
end
end
end PolarisedDeformation.kf
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge PadicHodge.G

namespace PolarisedDeformation.kf
noncomputable section
variable {l n : ℕ} [Fact l.Prime] {k : Fld} {P : Ideal Zb}

theorem localPullback_diagonal (j : Qb →+* Ql l) (χ : Fin n → G → (Ol l)ˣ) :
    localPullbackRep j (TensorProductLifting.dg χ) = dgL fun i g => Units.map (algebraMap (Ol l) (Ql l)).toMonoidHom (χ i (res j g)) :=
  funext fun g => Units.ext (by
    ext a b; simp only [localPullbackRep, gen, Matrix.GeneralLinearGroup.map_apply, TensorProductLifting.diagonalCharacters_val₂, dgL, Matrix.map_apply,
      Matrix.diagonal_apply]; split_ifs <;> simp)

theorem deRham_diagonal_characters (t : LocalLiftingRing.At l k P) (χ : Fin n → G → (Ol l)ˣ) (rw : IsRep (loc k P) (TensorProductLifting.dg χ)) :
    (D.cris n l k P (TensorProductLifting.dg χ) ↔ ∀ i, D.cris 1 l k P (c1 (χ i))) ∧
    ∀ a : Fin n → (Qb →+* Ql l) → ℤ, (∀ i, D.dR 1 l k P (c1 (χ i)) fun j => {a i j}) →
      D.dR n l k P (TensorProductLifting.dg χ) fun j => Finset.univ.val.map fun i => a i j := by
  have ho := fun j (hj : Ind j P) => ((trans l).op P j k hj t.1).1
  have rc : ∀ i, IsRep (loc k P) (c1 (χ i)) := fun i => by
    obtain ⟨j, hj⟩ := (trans l).ex P t.2.1 t.2.2
    refine ((trans l).rep 1 P j k _ hj t.1).2 ?_
    rw [c1, localPullback_diagonal]
    have := ((trans l).rep n P j k _ hj t.1).1 rw
    rw [localPullback_diagonal] at this
    exact (W.rep_diag (ho j hj)).1 this i
  refine ⟨⟨fun h i => ⟨⟨t.1, t.2.1, t.2.2, rc i⟩, fun j hj => ?_⟩, fun h => ⟨⟨t.1, t.2.1, t.2.2, rw⟩,
    fun j hj => ?_⟩⟩, fun a h => ⟨⟨t.1, t.2.1, t.2.2, rw⟩, fun j hj => ?_⟩⟩
  · have := h.2 j hj
    rw [localPullback_diagonal] at this
    rw [c1, localPullback_diagonal]
    exact ((local_admissibility_laws l).diag n _ _ (ho j hj)).1.1 this i
  · rw [localPullback_diagonal]
    exact ((local_admissibility_laws l).diag n _ _ (ho j hj)).1.2 fun i => by
      have := (h i).2 j hj; rwa [c1, localPullback_diagonal] at this
  · have hi := fun i => (h i).2 j hj
    simp only [c1, localPullback_diagonal] at hi
    rw [localPullback_diagonal]
    exact ⟨((local_admissibility_laws l).diag n _ _ (ho j hj)).2.1.2 fun i => (hi i).1,
      ((local_admissibility_laws l).diag n _ _ (ho j hj)).2.2 1 (fun i => a i j) fun i => ⟨(local_admissibility_laws l).hodgeTateOfDeRham _ _ _ (hi i).1, (hi i).2⟩⟩

theorem eps_clause (t : LocalLiftingRing.At l k P) (c : ℤ) (θ : G → (Ol l)ˣ)
    (hθ : ∀ g, eps l g ^ c * ((θ g : Ol l) : Ql l) = 1) :
    IsRep (loc k P) (c1 θ) ∧ D.cris 1 l k P (c1 θ) ∧ D.dR 1 l k P (c1 θ) fun _ => {c} := by
  have key : ∀ j, Ind j P → Crys (localGaloisComap j k P) (localPullbackRep j (c1 θ)) ∧
      HasHT (localGaloisComap j k P) (localPullbackRep j (c1 θ)) 1 {c} := fun j hj => by
    have ho := ((trans l).op P j k hj t.1).1
    have e : ∀ g ∈ localGaloisComap j k P, (localPullbackRep j (c1 θ) g).val =
        ((epsL g ^ (-c) : (Qp l)ˣ) : Qp l) • ((1 : LRep l 1) g).val := fun g _ => by
      have h1 := hθ (res j g)
      rw [(trans l).eps j g] at h1
      ext a b
      rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
      simp only [localPullbackRep, gen, Matrix.GeneralLinearGroup.map_apply, c1, TensorProductLifting.diagonalCharacters_val₂, Matrix.map_apply,
        Matrix.diagonal_apply_eq, Pi.one_apply, Units.val_one, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one, Units.val_zpow_eq_zpow_val, zpow_neg]
      rw [Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val]
      exact eq_inv_of_mul_eq_one_right h1
    have T := (local_admissibility_laws l).twist 1 (localGaloisComap j k P) 1 _ (-c) e
    have tr := (local_admissibility_laws l).triv 1 (localGaloisComap j k P) ho
    refine ⟨T.1 tr.1, fun i => ?_⟩
    rw [T.2.2.2 1 i, ← tr.2 1 (i + -c)]
    simp [Multiset.count_singleton, Multiset.count_replicate, add_neg_eq_zero, eq_comm]
  obtain ⟨j, hj⟩ := (trans l).ex P t.2.1 t.2.2
  have r : IsRep (loc k P) (c1 θ) := ((trans l).rep 1 P j k _ hj t.1).2 (key j hj).1.1
  exact ⟨r, ⟨⟨t.1, t.2.1, t.2.2, r⟩, fun j hj => (key j hj).1⟩,
    ⟨⟨t.1, t.2.1, t.2.2, r⟩, fun j hj => ⟨(local_admissibility_laws l).cris_dR _ _ _ (key j hj).1, (key j hj).2⟩⟩⟩

theorem card_clause {m : ℕ} {σ : Rep m (Ol l)} {h : LocalLiftingRing.HodgeTateWeightFamily l} (hσ : D.dR m l k P σ h)
    (j : Qb →+* Ql l) (hj : LocalLiftingRing.Induces j P) : (h j).card = m := by
  have hd := hσ.2 j hj
  obtain ⟨M, hM, hM'⟩ := ((local_admissibility_laws l).hodgeTateOfDeRham _ _ _ hd.1).2 1
  exact W.hasHodgeTateWeights_unique hM' hd.2 ▸ hM
end
end PolarisedDeformation.kf
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing

namespace PolarisedDeformation.kf
variable {l m n : ℕ} [Fact l.Prime] {H : Subgroup G}

theorem push_tensorRep {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (r : Rep m A) (w : Rep n A) :
    push f (tn r w) = tn (push f r) (push f w) := funext fun g => generalLinearGroup_map_tensorRep f r w g
theorem tensorRep_congr {A : Type} [CommRing A] {r r' : Rep m A} {w w' : Rep n A} {g : G} (h : r g = r' g)
    (h' : w g = w' g) : tn r w g = tn r' w' g := by simp only [tn, h, h']

theorem continuous_tensorRep {A : Type} [CommRing A] {𝔞 : Ideal A} {u : Rep m A} {v : Rep n A} (c : Cont H 𝔞 u)
    (d : Cont H 𝔞 v) : Cont H 𝔞 (tn u v) := fun N => by
  obtain ⟨U, hU, c⟩ := c N
  obtain ⟨V, hV, d⟩ := d N
  refine ⟨U ∩ V, Filter.inter_mem hU hV, fun g x y => (one_mod _ _).2 ?_⟩
  rw [generalLinearGroup_map_tensorRep, tensorRep_congr (r' := 1) (w' := 1) ((one_mod _ _).1 (c g x.1 y)) ((one_mod _ _).1 (d g x.2 y))]
  exact Units.ext (by simp [tensorRep_val_eq_kronecker₂, PadicHodge.W.finKronecker_one₃])

theorem regular_comp_tensorRep (a : Alg) (hH : Good l H) (w : Rep n (Ol l)) (hw : IsRep H w) {ρ₀ : Rep m (Ol l)}
    (f : Rep (m * n) (Ol l) → Ql l) :
    (Reg H (red (tn ρ₀ w)) f → Reg H (red ρ₀) fun σ => f (tn σ w)) ∧
    ∀ f' : Rep (n * m) (Ol l) → Ql l, Reg H (red (tn w ρ₀)) f' → Reg H (red ρ₀) fun σ => f' (tn w σ) := by
  obtain ⟨E, fd, e⟩ := a.defFld l n H w hH hw
  obtain ⟨wE, w1, w2, w3⟩ := a.lift_self fd hw e
  have k : ∀ {A B : Type} [CommRing A] [CommRing B] (j : OE E →+* A) (π : A →+* B)
      (t : Ol l →+* B), π.comp j = t.comp (coefficientRingInclusion₂ E) → ∀ g ∈ H,
      push π (push j wE) g = Matrix.GeneralLinearGroup.map t (w g) :=
    fun j π t e g hg => by rw [← w1 g hg, push, push, push, map_map', map_map', e]
  have cw := fun {A : Type} [CommRing A] (j : OE E →+* A) (𝔞 : Ideal A)
    (h : ∀ o : OE E, ‖(o : Ql l)‖ < 1 → j o ∈ 𝔞) =>
      Cont.push j (fun o ho => h o ((a.self_mem fd o).1 ho)) w3
  refine ⟨fun hf => a.op hH (fun σ => tn σ w) fd (fun A _ j 𝔞 ρ h c lam => ⟨tn ρ (push j wE),
    isHom_tensorRep h (IsHom.isHom_push₂ j w2), continuous_tensorRep c (cw j 𝔞 lam), fun π e p g hg => ?_, fun x σ e p g hg => ?_⟩) hf,
    fun f' hf => a.op hH (fun σ => tn w σ) fd (fun A _ j 𝔞 ρ h c lam => ⟨tn (push j wE) ρ,
    isHom_tensorRep (IsHom.isHom_push₂ j w2) h, continuous_tensorRep (cw j 𝔞 lam) c, fun π e p g hg => ?_, fun x σ e p g hg => ?_⟩) hf⟩
  · rw [push_tensorRep, reduction_tensorRep]; exact tensorRep_congr (p g hg) (k j π _ e g hg)
  · rw [push_tensorRep, generic_tensorRep]; exact tensorRep_congr (p g hg) (k j x _ (e.trans sub_comp) g hg)
  · rw [push_tensorRep, reduction_tensorRep]; exact tensorRep_congr (k j π _ e g hg) (p g hg)
  · rw [push_tensorRep, generic_tensorRep]; exact tensorRep_congr (k j x _ (e.trans sub_comp) g hg) (p g hg)

theorem connected_tensorRep (a : Alg) (hH : Good l H) {S : Rep m (Ol l) → Prop} {S₂ : Rep n (Ol l) → Prop}
    {S' : Rep (m * n) (Ol l) → Prop} {ρ₁ ρ₂ : Rep m (Ol l)} {w₁ w₂ : Rep n (Ol l)}
    (c : Conn H S ρ₁ ρ₂) (d : Conn H S₂ w₁ w₂)
    (hm : ∀ σ w, IsRep H σ → IsRep H w → S σ → S₂ w → S' (tn σ w)) :
    Conn H S' (tn ρ₁ w₁) (tn ρ₂ w₂) := by
  obtain ⟨Z, z1, z2, z3, z4, z5⟩ := c
  obtain ⟨Y, y1, y2, y3, y4, y5⟩ := d
  have rd : ∀ σ ∈ Z, ∀ w ∈ Y, ∀ g ∈ H, red (tn σ w) g = red (tn ρ₁ w₁) g :=
    fun σ x w y g hg => by rw [reduction_tensorRep, reduction_tensorRep]; exact tensorRep_congr ((z1 x).2 g hg) ((y1 y).2 g hg)
  refine ⟨{t | ∃ σ ∈ Z, ∃ w ∈ Y, t = tn σ w}, ?_, ?_, fun f g hf hg e => ?_,
    ⟨_, z4, _, y4, rfl⟩, ⟨_, z5, _, y5, rfl⟩⟩
  · rintro _ ⟨σ, x, w, y, rfl⟩; exact ⟨isRep_tensorRep_of_isRep (z1 x).1 (y1 y).1, rd σ x w y⟩
  · rintro _ ⟨σ, x, w, y, rfl⟩; exact hm σ w (z1 x).1 (y1 y).1 (z2 σ x) (y2 w y)
  · have L := fun f (hf : Reg H (red (tn ρ₁ w₁)) f) w (y : w ∈ Y) =>
      (regular_comp_tensorRep a hH w (y1 y).1 f).1 (hf.congr fun g hg => (rd _ z4 w y g hg).symm)
    have R := fun f (hf : Reg H (red (tn ρ₁ w₁)) f) σ (x : σ ∈ Z) =>
      (regular_comp_tensorRep (ρ₀ := w₁) a hH σ (z1 x).1 (fun _ => 0)).2 f
        (hf.congr fun g hg => (rd σ x _ y4 g hg).symm)
    by_contra t
    push Not at t
    obtain ⟨⟨_, ⟨σ, x, w, y, rfl⟩, p⟩, _, ⟨σ', x', w', y', rfl⟩, q⟩ := t
    have : ∃ v ∈ Y, f (tn σ v) * g (tn σ' v) ≠ 0 := by
      by_contra t
      push Not at t
      exact (y3 _ _ (R f hf σ x) (R g hg σ' x') t).elim (fun z => p (z w y)) fun z => q (z w' y')
    obtain ⟨v, v1, v2⟩ := this
    exact (z3 _ _ (L f hf v v1) (L g hg v v1) fun τ t => e _ ⟨τ, t, v, v1, rfl⟩).elim
      (fun z => left_ne_zero_of_mul v2 (z σ x)) fun z => right_ne_zero_of_mul v2 (z σ' x')
end PolarisedDeformation.kf
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing

namespace PolarisedDeformation.kf
variable {l m n : ℕ} [Fact l.Prime] {H : Subgroup G}

theorem iso_tensorRep {A : Type} [CommRing A] {r r' : Rep m A} {w w' : Rep n A} (h : Iso H r r')
    (h' : Iso H w w') : Iso H (tn r w) (tn r' w') := by
  obtain ⟨X, hX⟩ := h
  obtain ⟨Y, hY⟩ := h'
  refine ⟨PadicHodge.W.krG X Y, fun g hg => Units.ext ?_⟩
  rw [Units.val_mul, Units.val_mul, tensorRep_val_eq_kronecker₂, tensorRep_val_eq_kronecker₂, hX g hg, hY g hg]
  simp only [Units.val_mul, PadicHodge.W.krG, Units.inv_mk, PadicHodge.W.finKronecker_mul₃]

theorem connects_tensorRep {k : Fld} {P : Ideal Zb} {σ σ' : Rep m (Ol l)} {w w' : Rep n (Ol l)}
    (h : simB PadicHodge.D m l k P σ σ') (h' : simB PadicHodge.D n l k P w w') :
    simB PadicHodge.D (m * n) l k P (tn σ w) (tn σ' w') := by
  have Q := BreuilKisin.deformationRing_hypotheses_holds
  obtain ⟨fd, hP, X, h1, h2⟩ := (Q.si m l k P _ _).1 h
  obtain ⟨-, -, Y, h3, h4⟩ := (Q.si n l k P _ _).1 h'
  have g := Q.good (l := l) fd hP
  refine Q.res fd le_rfl (.refl _ _) (iso_tensorRep (iso_conjRep₂ X σ') (iso_conjRep₂ Y w')).symm ?_
  by_cases hl : (l : Zb) ∈ P
  · obtain ⟨a, k₁, l₁, f₁, c₁⟩ := h2 hl
    obtain ⟨b, k₂, l₂, f₂, c₂⟩ := h4 hl
    have t : LocalLiftingRing.At l k P := ⟨fd, hP, hl⟩
    have f := fd_sup f₁ f₂
    have le := l₁.trans (le_sup_left (b := k₂))
    exact Q.of_conn (h := fun j => multisetSumset (a j) (b j)) t le f (connected_tensorRep Q.a g c₁ c₂
      fun u v r r' s s' => ⟨deRham_tensor s.1 s'.1, crystalline_tensorRep
        (Q.S_res (X := 1) t t le_rfl l₁ f le_sup_left le f₁ r s (by simp)).2
        (Q.S_res (X := 1) t t le_rfl l₂ f le_sup_right le f₂ r' s' (by simp)).2⟩)
  · refine Q.of_conn' (X := 1) fd hP hl ?_
    rw [conjRep_one₂]
    exact connected_tensorRep Q.a g (h1 hl) (h3 hl) fun _ _ _ _ _ _ => trivial
end PolarisedDeformation.kf
end
section

namespace PolarisedDeformation

theorem K.sim : K.Sim := by
  intro l m n _ k P σ w t rσ rw
  refine ⟨kf.crystalline_tensorRep, fun h h' => kf.deRham_tensor, fun hτ => ⟨fun hn hw => kf.cris_left hτ hn hw rσ,
    fun hm hσ => kf.cris_right hτ hm hσ rw⟩, fun σ' w' => kf.connects_tensorRep, fun χ e => ?_,
    fun c θ hθ => kf.eps_clause t c θ hθ, fun h hσ j hj => kf.card_clause hσ j hj⟩
  subst e
  exact kf.deRham_diagonal_characters t χ rw

end PolarisedDeformation
end
