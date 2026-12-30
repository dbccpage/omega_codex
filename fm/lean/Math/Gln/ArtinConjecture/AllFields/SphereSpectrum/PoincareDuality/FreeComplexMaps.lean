import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.DiagramsOfComplexes
noncomputable section
open CategoryTheory Function
open scoped TensorProduct Classical
open ArtinSoluble.Z.K hiding ExactAt cob
namespace ArtinAllFields.SphereSpectrum.PoincareDuality₃
open Ch
variable {p : ℕ} [Fact p.Prime] {P Q N J Y : Type} [Group P] [Group Q] [AddCommGroup N] {T X : Cx p (SingleObj Q)} {q : P →* Q}

theorem exists_basis {I B : Type} [SmallCategory I] {E : Cx p I} {o : B → I} {x} (h : E.IsBasis o x) (i) :
    ∃ b : Module.Basis (Σ b, o b ⟶ i) (ZMod p) (E.M i), ∀ s, b s = E.map s.2 (x s.1) :=
  ⟨.ofRepr (LinearEquiv.ofBijective _ (h.basis i)).symm, by simp⟩

abbrev Sp (T : Cx p (SingleObj Q)) : Type := T.M (SingleObj.star Q)

abbrev mv (T : Cx p (SingleObj Q)) (g : Q) : Sp T →+ Sp T := T.map (i := SingleObj.star Q) (j := SingleObj.star Q) g

theorem one_mv (t) : mv T 1 t = t := T.map_id _ t
theorem mul_mv (g h : Q) (t) : mv T (g * h) t = mv T g (mv T h t) := T.map_comp (j := SingleObj.star Q) h g t

theorem free_tensor {I : Type} [SmallCategory I] {E S : Cx p I} {u : I ⥤ SingleObj Q} (β : E.Tens (T.comap u) S) (e : E.Free) (f : T.Free) : S.Free := by
  obtain ⟨B, o, x, hx⟩ := e
  obtain ⟨C, c, hc⟩ : ∃ (C : Type) (c : Module.Basis C (ZMod p) (Sp T)), ∀ i, ∃ n, c i ∈ DifferentialGrading.X n := by
    obtain ⟨_, _, _, h⟩ := f
    obtain ⟨c, e⟩ := exists_basis h (SingleObj.star Q)
    exact ⟨_, c, fun i => e i ▸ ⟨_, (T.isHom _).deg (h.deg _).choose_spec⟩⟩
  refine ⟨B × C, (o ·.1), fun b => β.mul _ (x b.1) (c b.2), fun b => ⟨_, β.deg _ (hx.deg _).choose_spec (hc _).choose_spec⟩, fun i => ?_⟩
  obtain ⟨b, hb⟩ := exists_basis hx i
  let g (g : Q) : Sp T ≃ₗ[ZMod p] T.M (u.obj i) := ⟨(mv T g).toZModLinearMap p, mv T g⁻¹,
    fun t => (mul_mv ..).symm.trans (by rw [inv_mul_cancel, one_mv]), fun t => (mul_mv ..).symm.trans (by rw [mul_inv_cancel]; exact one_mv t)⟩
  let a := ((Finsupp.basis fun s : Σ b, o b ⟶ i => c.map (g (u.map s.2))).map
    ((TensorProduct.equivFinsuppOfBasisLeft b).symm ≪≫ₗ (β.isTensorProduct i).equiv)).reindex (ι' := Σ b : B × C, o b.1 ⟶ i)
    ⟨fun s => ⟨(s.1.1, s.2), s.1.2⟩, fun s => ⟨⟨s.1.1, s.2⟩, s.1.2⟩, fun _ => rfl, fun _ => rfl⟩
  have : (fun s : Σ b : B × C, o b.1 ⟶ i => S.map s.2 (β.mul _ (x s.1.1) (c s.1.2))) = a := funext fun s => (β.nat ..).trans (by simp [a, hb]; rfl)
  rw [this, ← a.coe_repr_symm]; exact a.repr.symm.bijective

section
variable (f : T.Free) (su : Surjective q) (ρ : P → N →+ N) (hρ : ∀ g h a, ρ (g * h) a = ρ g (ρ h a))
include f su hρ

theorem exists_of_rel (R : Sp T → N → Prop) (sub : ∀ t a t' a', R t a → R t' a' → R (t - t') (a - a')) (act : ∀ g t a, R t a → R (mv T (q g) t) (ρ g a))
    (ker : ∀ t a, R t a → ∀ g, q g = 1 → ρ g a = a) [Module (ZMod p) N] (ex : ∀ t, ∃ a, R t a) :
    ∃ H : Sp T →+ N, (∀ g t, H (mv T (q g) t) = ρ g (H t)) ∧ ∀ t, R t (H t) := by
  obtain ⟨B, x, b, hb⟩ : ∃ (B : Type) (x : B → Sp T) (b : Module.Basis (Σ _ : B, Q) (ZMod p) (Sp T)), ∀ s, b s = mv T s.2 (x s.1) :=
    let ⟨B, _, x, h⟩ := f; ⟨B, x, exists_basis h _⟩
  choose v hv using ex
  choose s hs using su
  obtain ⟨H, e⟩ : ∃ H : Sp T →ₗ[ZMod p] N, ∀ i, H (b i) = ρ (s i.2) (v (x i.1)) := ⟨b.constr ℕ _, b.constr_basis ℕ _⟩
  refine ⟨H, fun g => LinearMap.congr_fun (b.ext (f₁ := H ∘ₗ (mv T (q g)).toZModLinearMap p) (f₂ := (ρ g).toZModLinearMap p ∘ₗ H) fun i => ?_), fun t => ?_⟩
  · change H (mv T _ _) = ρ g (H _)
    rw [e, hb, ← mul_mv, ← hb ⟨_, _⟩, e]
    conv_lhs => rw [← ker _ _ (hv (x i.1)) ((s (q g * i.2))⁻¹ * (g * s i.2)) (by simp [hs, mul_assoc]), ← hρ, mul_inv_cancel_left, hρ]
  · refine (Submodule.span_le (p := AddSubgroup.toZModSubmodule p (.ofSub {t | R t (H t)} ⟨0, by simpa using sub _ _ _ _ (hv 0) (hv 0)⟩
      fun _ a _ b => by simpa [sub_eq_add_neg] using sub _ _ _ _ a b))).2 (Set.range_subset_iff.2 fun i => ?_) (b.mem_span t)
    change R _ _
    rw [e, hb]; simpa only [hs] using act (s i.2) _ _ (hv _)

theorem exists_of_rel₂ (R : ℤ → Sp T → N → N → Prop) (zero : ∀ n, R n 0 0 0) (sub : ∀ n t a b t' a' b', R n t a b → R n t' a' b' → R n (t - t') (a - a') (b - b'))
    (act : ∀ n g t a b, R n t a b → R n (mv T (q g) t) (ρ g a) (ρ g b)) (ker : ∀ n t a b, R n t a b → ∀ g, q g = 1 → ρ g b = b) [Module (ZMod p) N]
    (ex : ∀ n, ∀ t ∈ DifferentialGrading.X n, ∀ a, R (n - 1) (d t) 0 a → ∃ b, R n t a b) :
    ∃ H : Sp T →+ N, (∀ g t, H (mv T (q g) t) = ρ g (H t)) ∧ ∀ n, ∀ t ∈ DifferentialGrading.X n, R n t (H (d t)) (H t) := by
  have dg := T.isDG (SingleObj.star Q)
  have hom (g) : IsHom 0 (mv T g) := T.isHom _
  have neg {n} {t : Sp T} (m : t ∈ DifferentialGrading.X n) (l : n < 0) : t = 0 := by simpa [dg.neg n l] using m
  let G (n : ℕ) (H : Sp T →+ N) := (∀ g t, H (mv T (q g) t) = ρ g (H t)) ∧ ∀ t ∈ DifferentialGrading.X n, R (n - 1) (d t) 0 (H (d t))
  have step (n H) (h : G n H) : ∃ K, G (n + 1) K ∧ ∀ t ∈ DifferentialGrading.X n, R n t (H (d t)) (K t) := by
    obtain ⟨K, e, r⟩ := exists_of_rel f su ρ hρ (fun t => R n (dg.part n t) (H (d (dg.part n t))))
      (fun _ _ _ _ a b => by simpa only [map_sub] using sub _ _ _ _ _ _ _ a b)
      (fun g t a r => by have := act _ g _ _ _ r; rwa [← h.1, ← (hom _).comm, (hom _).deg.map_part dg dg, add_zero] at this)
      (fun _ => ker _ _ _) fun t => ex _ _ (dg.part_mem ..) _ (h.2 _ (dg.part_mem ..))
    have r (t) (m : t ∈ DifferentialGrading.X n) : R n t (H (d t)) (K t) := by simpa only [dg.part_self m] using r t
    exact ⟨K, ⟨e, fun t m => by simpa [dg.dd] using r (d t) (by simpa using dg.d_mem m)⟩, r⟩
  choose! nx hG hR using step
  let K (n : ℕ) : Sp T →+ N := n.rec 0 nx
  have good (n : ℕ) : G n (K n) := by
    induction n with
    | zero => exact ⟨by simp [K], fun t m => by simpa [neg (dg.d_mem m) (by simp)] using zero _⟩
    | succ n ih => exact hG _ _ ih
  obtain ⟨H, e⟩ : ∃ H : Sp T →+ N, ∀ n, ∀ t ∈ DifferentialGrading.X n, H t = K (n + 1).toNat t :=
    let ⟨H, e⟩ := dg.exists_glue fun n => (K (n + 1).toNat).toZModLinearMap p; ⟨H, e⟩
  refine ⟨H, fun g => dg.induct (fun n t m => ?_) (by simp +contextual), fun n t m => ?_⟩
  · rw [e _ _ m, e _ _ ((hom _).deg m), add_zero, (good _).1]
  · obtain l | l := lt_or_ge n 0
    · simpa [neg m l] using zero _
    lift n to ℕ using l
    simpa [e _ _ m, e _ _ (dg.d_mem m)] using hR _ _ (good n) t m
end

variable [TopologicalSpace Y] [MulAction P Y] [MulAction P J]

variable (q) in
structure ToCech (F : Sp T →+ List J → Y → ZMod p) : Prop where
  nil : ∀ t y, F t [] y = 0
  lc : ∀ t τ, IsLocallyConstant (F t τ)
  eqv : ∀ g t τ y, F (mv T (q g) t) τ y = F t (τ.map (g⁻¹ • ·)) (g⁻¹ • y)

variable (q) in
def cech : AddSubgroup (List J → Y → ZMod p) where
  carrier := {f | (∀ y, f [] y = 0) ∧ (∀ τ, IsLocallyConstant (f τ)) ∧ ∀ g, q g = 1 → ∀ τ y, f (List.map (g • ·) τ) (g • y) = f τ y}
  zero_mem' := ⟨by simp, fun _ => .const 0, by simp⟩
  add_mem' a b := ⟨by simp [a.1, b.1], fun τ => (a.2.1 τ).add (b.2.1 τ), by simp +contextual [a.2.2, b.2.2]⟩
  neg_mem' a := ⟨by simp [a.1], fun τ => (a.2.1 τ).neg, by simp +contextual [a.2.2]⟩

variable (q) in
def IsLimit (Z : J → Set Y) (D : ℤ) (Θ : Sp X →+ List J → Y → ZMod p) : Prop := ∀ n, ∀ x ∈ DifferentialGrading.X n, d x = 0 → ∀ f ∈ cech q,
  (∀ τ y, (∀ j ∈ τ, y ∈ Z j) → n + τ.length = D + 1 → Θ x τ y = cob (f · y) τ) →
    ∃ w ∈ DifferentialGrading.X (n + 1), ∃ g ∈ cech q, d w = x ∧ ∀ τ y, (∀ j ∈ τ, y ∈ Z j) → n + τ.length = D → Θ w τ y - cob (g · y) τ = f τ y

theorem IsLimit.lift [ContinuousConstSMul P Y] {Z : J → Set Y} {D : ℤ} {Θ : Sp X →+ List J → Y → ZMod p} (h : IsLimit q Z D Θ) (hΘ : ToCech q Θ)
    (hZ : ∀ (g : P) j, ∀ y ∈ Z j, g • y ∈ Z (g • j)) (fr : T.Free) (su : Surjective q) (s e : ℤ) (f : Sp T →+ Sp X) (deg : Deg e f)
    (eqv : ∀ g t, f (mv T g t) = mv X g (f t)) (comm : ∀ t, d (f t) = s • f (d t)) {F : Sp T →+ List J → Y → ZMod p} (hF : ToCech q F)
    (cl : ∀ t τ y, (∀ j ∈ τ, y ∈ Z j) → Θ (f t) τ y - cob (F t · y) τ = s * F (d t) τ y) :
    ∃ (G : Sp T →+ Sp X) (H : Sp T →+ List J → Y → ZMod p), IsNat (𝟭 _) T X (e + 1) (fun _ => G) ∧ ToCech q H ∧ (∀ t, d (G t) + s • G (d t) = f t) ∧
      ∀ n, ∀ t ∈ DifferentialGrading.X n, ∀ τ y, (∀ j ∈ τ, y ∈ Z j) → n + e + τ.length = D → Θ (G t) τ y - cob (H t · y) τ + s * H (d t) τ y = F t τ y := by
  have hom (g) : IsHom 0 (mv X g) := X.isHom _
  obtain ⟨ρ, hρ⟩ : ∃ ρ : P → Sp X × (List J → Y → ZMod p) →+ Sp X × (List J → Y → ZMod p),
      ∀ g a, ρ g a = (mv X (q g) a.1, fun τ y => a.2 (τ.map (g⁻¹ • ·)) (g⁻¹ • y)) :=
    ⟨fun g => (mv X (q g)).prodMap (.mk' (fun a τ y => a (τ.map (g⁻¹ • ·)) (g⁻¹ • y)) fun _ _ => rfl), fun _ _ => rfl⟩
  refine (exists_of_rel₂ fr su ρ (fun g h a => by simp [hρ, mul_mv, mul_smul, comp_def])
    (fun n t a b => b.1 ∈ DifferentialGrading.X (n + e + 1) ∧ b.2 ∈ cech q ∧ d b.1 + s • a.1 = f t ∧
      ∀ τ y, (∀ j ∈ τ, y ∈ Z j) → n + e + τ.length = D → Θ b.1 τ y - cob (b.2 · y) τ + s * a.2 τ y = F t τ y) (by simp) ?_ ?_ ?_ ?_).elim ?_
  · intro n t a b t' a' b' r r'
    refine ⟨sub_mem r.1 r'.1, sub_mem r.2.1 r'.2.1, by simp [← r.2.2.1, ← r'.2.2.1, smul_sub]; abel, fun τ y m l => ?_⟩
    simp [cob_sub, ← r.2.2.2 τ y m l, ← r'.2.2.2 τ y m l]; ring
  · rintro n g t a b ⟨m, c, r, r'⟩
    simp only [hρ]
    refine ⟨by simpa using (hom _).deg m, ⟨fun _ => c.1 _, fun _ => (c.2.1 _).comp_continuous (continuous_const_smul _), fun γ k τ y => ?_⟩,
      by simp [eqv, ← r, (hom _).comm], fun τ y m l => ?_⟩
    · simpa [mul_smul, comp_def] using c.2.2 (g⁻¹ * γ * g) (by simp [k]) (τ.map (g⁻¹ • ·)) (g⁻¹ • y)
    · rw [hΘ.eqv, hF.eqv, ← r' _ _ (List.forall_mem_map.2 fun j e => hZ _ _ _ (m j e)) (by simpa), cob_map]
  · intro n t a b r g k
    simp only [hρ, k, one_mv, r.2.1.2.2 g⁻¹ (by simp [k])]
  · rintro n t mt a ⟨m, c, r, r'⟩
    have mF : F t ∈ cech q := ⟨hF.nil t, hF.lc t, fun g k τ y => by simpa [k, one_mv] using (hF.eqv g⁻¹ t τ y).symm⟩
    obtain ⟨w, mw, g, mg, u, v⟩ := h (n + e) (f t - s • a.1) (sub_mem (deg mt) (zsmul_mem (by convert m using 2; ring) _)) (by simp [comm, ← r]) _
      (sub_mem mF (zsmul_mem c s)) fun τ y m l => by
        have := r' τ y m (by omega)
        simp [cob_sub, cob_mul] at this ⊢
        linear_combination cl t τ y m - s * this
    exact ⟨(w, g), mw, mg, by simp [u], fun τ y m l => by simp [v τ y m l]⟩
  · rintro H ⟨i, r⟩
    have dg := T.isDG (SingleObj.star Q)
    have c : ∀ t, (H t).2 ∈ cech q := dg.induct (fun n t m => (r n t m).2.1) fun _ _ a b => by simpa using add_mem a b
    have i' : ∀ (g : Q) t, (H (mv T g t)).1 = mv X g (H t).1 := su.forall.2 (by simp [i, hρ])
    exact ⟨(AddMonoidHom.fst _ _).comp H, (AddMonoidHom.snd _ _).comp H,
      ⟨fun _ => map_add ((AddMonoidHom.fst _ _).comp H), fun _ n t m => add_assoc n e 1 ▸ (r n t m).1, i'⟩,
      ⟨fun t => (c t).1, fun t => (c t).2.1, by simp [i, hρ]⟩,
      dg.induct (fun n t m => (r n t m).2.2.1) fun _ _ a b => by simp only [map_add, ← a, ← b, smul_add]; abel, fun n t m => (r n t m).2.2.2⟩

end ArtinAllFields.SphereSpectrum.PoincareDuality₃
