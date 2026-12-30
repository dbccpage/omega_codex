import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LimitLattices.Operators

open Filter Topology Matrix
noncomputable section
namespace HeightLimitLattices
open AbcFoundations FiniteLengthSystem Fintype

theorem ev_choice {l : Filter ℕ} {T : ℕ → Type*} (d : ∀ j, T j) {p : ∀ j, T j → Prop}
    (h : ∀ᶠ j in l, ∃ x, p j x) : ∃ f : ∀ j, T j, ∀ᶠ j in l, p j (f j) := by
  have : ∀ j, ∃ x : T j, (∃ y, p j y) → p j x := fun j => by
    by_cases c : ∃ y, p j y
    · exact c.imp fun _ h _ => h
    · exact ⟨d j, fun c' => (c c').elim⟩
  choose f hf using this
  exact ⟨f, h.mono hf⟩

namespace Obj
variable {A : Arith} {κ : Type} [Fintype κ]
omit [Fintype κ] in
theorem object_rename_add (g) (X Y : Obj A κ) : (X.add Y).ren g = (X.ren g).add (Y.ren g) :=
  congrArg (X.add Y).on ((A.act.hom g).app_oplus X.S Y.S)
omit [Fintype κ] in
theorem ren_inv (g) (X : Obj A κ) : (X.ren g).ren g⁻¹ = X := congrArg X.on (A.act.inv_app g X.S)
end Obj

namespace Lim
open Scale
variable {A : Arith} {dg : Degree A} {C : ℝ} {s : Scale} {k : s.Amb}
  (M : MorLaws A) (Ln : LenLaws dg C) (Λ : Lim dg k) {X Y : Seq A k}
include Ln
theorem val_class_rename (g : ℕ → GG Name) (h : Adm X) : val (Λ.cls fun j => (X j).ren (g j)) = val (Λ.cls X) :=
  ((Λ.val_cls _ (h.admissible_relabel g)).congr (h.1.mono fun _ c => Ln.ren _ _ c)).unique (Λ.val_cls _ h)
include M
theorem class_rename_le (g : ℕ → GG Name) (h : Adm X) (h' : Adm Y) (l : Λ.cls X ≤ Λ.cls Y) :
    (Λ.cls fun j => (X j).ren (g j)) ≤ Λ.cls fun j => (Y j).ren (g j) := by
  refine sup_eq_right.1 (ValLat.eq_of_le_of_val_le le_sup_right ?_).symm
  have e := val_class_rename Ln Λ g (h.add M h')
  simp only [Obj.object_rename_add] at e
  rw [Λ.cls_add _ _ (h.admissible_relabel g) (h'.admissible_relabel g), Λ.cls_add _ _ h h', sup_eq_right.2 l] at e
  rw [e, val_class_rename Ln Λ g h']
theorem rename_class (g : ℕ → GG Name) (h : Adm X) : Λ.relabelLimit g (Λ.cls X) = Λ.cls fun j => (X j).ren (g j) :=
  le_antisymm (class_rename_le M Ln Λ g (Λ.rep_adm _) h (Λ.cls_rep _).le) (class_rename_le M Ln Λ g h (Λ.rep_adm _) (Λ.cls_rep _).ge)
theorem rename_iso (g : ℕ → GG Name) : ∃ e : Λ.W ≃o Λ.W, (∀ x, e x = Λ.relabelLimit g x) ∧
    (∀ x, val (e x) = val x) ∧ ∀ X, Adm X → e (Λ.cls X) = Λ.cls fun j => (X j).ren (g j) := by
  have l : ∀ (g : ℕ → GG Name) x, Λ.relabelLimit (fun j => (g j)⁻¹) (Λ.relabelLimit g x) = x := fun g x => by
    refine (rename_class M Ln Λ _ ((Λ.rep_adm x).admissible_relabel g)).trans ?_
    simp only [Obj.ren_inv]
    exact Λ.cls_rep x
  have r : ∀ x, Λ.relabelLimit g (Λ.relabelLimit (fun j => (g j)⁻¹) x) = x := fun x => by simpa using l (fun j => (g j)⁻¹) x
  have m : ∀ g, Monotone (Λ.relabelLimit g) := fun g x y h =>
    class_rename_le M Ln Λ g (Λ.rep_adm x) (Λ.rep_adm y) (by rwa [Λ.cls_rep, Λ.cls_rep])
  exact ⟨Equiv.toOrderIso ⟨_, _, l g, r⟩ (m _) (m _), fun _ => rfl,
    fun x => (val_class_rename Ln Λ g (Λ.rep_adm x)).trans (by rw [Λ.cls_rep]), fun _ h => rename_class M Ln Λ g h⟩
theorem off {ρ : ℕ → Type} [∀ j, Fintype (ρ j)] (b : ∀ j, Matrix (ρ j) (X j).ι ℝ) {C' c : ℝ} (h : Adm X)
    (h' : Adm Y) (hC : 0 ≤ C') (m : ∀ᶠ j in (s.U : Filter ℕ), Obj.MorOn (s.r j) (C' * s.et j) (X j) (Y j) (b j))
    (hc : ∀ c' > c, ∀ᶠ j in (s.U : Filter ℕ), (card (ρ j) : ℝ) ≤ c' * s.w j) :
    ValLat.rel (Λ.cls X) (Λ.cls Y) ≤ c := by
  obtain ⟨Z, hZ⟩ := ev_choice X ((h.1.and (h'.1.and m)).mono fun j c =>
    Ln.off c.1 c.2.1 (s.r_pos j).le (mul_nonneg hC (s.et_pos j).le) c.2.2)
  have a : Adm (k := k) Z := ⟨hZ.mono fun _ c => c.1, h.sm.of_le (hZ.mono fun _ c => c.2.1.le)⟩
  have l : Λ.cls Z ≤ Λ.cls X ⊓ Λ.cls Y :=
    le_inf (Λ.le_of_mor _ _ a h (.const M a le_rfl (hZ.mono fun _ c => c.2.2.1)))
      (Λ.le_of_mor _ _ a h' (.of M a hC zero_le_one (fun _ => le_rfl) (hZ.mono fun _ c => c.2.2.2.1)))
  refine le_of_forall_gt_imp_ge_of_dense fun c' hc' => ?_
  have := (Λ.val_cls _ h).le ((Λ.val_cls _ a).add (s.to_const c')) ((h.sm.add (HasNegligibleMargin.of_bdd (hc c' hc'))).mu C) (by
    filter_upwards [hZ, hc c' hc'] with j u v
    nlinarith [u.2.2.2.2, mul_le_mul_of_nonneg_left v (s.r_pos j).le])
  rw [ValLat.rel]
  linarith [ValLat.val_mono l]
omit M in
theorem defect (φ : ∀ j, Matrix (Y j).ι (X j).ι ℚ) {C' c : ℝ} (h : Adm X) (h' : Adm Y) (hC : 0 ≤ C')
    (m : ∀ᶠ j in (s.U : Filter ℕ), (X j).S.map (φ j) = (Y j).S ∧
      ∀ x, Obj.Near (s.r j) (C' * s.et j) (X j) (Y j) (φ j) x)
    (hc : ∀ c' > c, ∀ᶠ j in (s.U : Filter ℕ), HeightForForm dg (X j).S (X j).Q - HeightForForm dg (Y j).S (Y j).Q -
      HeightForForm dg (kerQ (φ j) (X j).S) (X j).Q - tauQ (φ j) (X j).S ≤ c' * (s.r j * s.w j)) :
    val (Λ.cls Y) ≤ val (Λ.cls X) + c := by
  rw [← sub_le_iff_le_add']
  refine le_of_forall_gt_imp_ge_of_dense fun c' hc' => sub_le_iff_le_add'.2 ?_
  refine (Λ.val_cls _ h').le ((Λ.val_cls _ h).add (s.to_const c')) ((h.sm.add h'.sm).er hC C) ?_
  filter_upwards [h.1, h'.1, m, hc c' hc'] with j a b u v
  linarith [Ln.defect a b (mul_nonneg hC (s.et_pos j).le) u.1 u.2]

theorem exists_red (X : Seq A k) (L : ℕ → Type) [∀ j, RkLat (L j)] (N : Type) [RkLat N]
    (U : RkLat.IsUltra s.U L N) (e : ∀ j, LatticeHom (L j) (A.M.Sub (X j).ι)) (D : ∀ j, Sublattice (L j))
    (ε : ℕ → ℝ) (h : Adm X) (hε : s.NormalizedTendsto ε 0)
    (hD : ∀ᶠ j in (s.U : Filter ℕ), ValLat.cl (D j : Set (L j)) = Set.univ ∧ ∀ x ∈ D j, A.Word (e j x) ∧
      |((X j).on (e j x)).len dg (s.r j) - s.r j * s.w j * val x| ≤ ε j) :
    ∃ red : N →o Λ.W, (∀ x, val (red x) = val x) ∧
      (∀ x : ∀ j, L j, (∀ᶠ j in (s.U : Filter ℕ), x j ∈ D j) → red (U.cls x) = Λ.cls fun j => (X j).on (e j (x j))) ∧
      ∀ x y : ∀ j, L j, (∀ᶠ j in (s.U : Filter ℕ), x j ∈ D j ∧ y j ∈ D j) →
        (∀ c > 0, ∀ᶠ j in (s.U : Filter ℕ), HeightForForm dg (e j (x j)) (X j).Q + HeightForForm dg (e j (y j)) (X j).Q -
          HeightForForm dg (e j (x j ⊔ y j)) (X j).Q - HeightForForm dg (e j (x j ⊓ y j)) (X j).Q ≤ c * (s.r j * s.w j)) →
        red (U.cls x ⊔ U.cls y) = red (U.cls x) ⊔ red (U.cls y) ∧
        red (U.cls x ⊓ U.cls y) = red (U.cls x) ⊓ red (U.cls y) := by
  let G : (∀ j, L j) → Prop := fun x => ∀ᶠ j in (s.U : Filter ℕ), x j ∈ D j
  let R : (∀ j, L j) → Λ.W := fun x => Λ.cls fun j => (X j).on (e j (x j))
  have wd : ∀ x, G x → ∀ᶠ j in (s.U : Filter ℕ), A.Word (e j (x j)) := fun x g =>
    (hD.and g).mono fun _ c => (c.1.2 _ c.2).1
  have ad : ∀ x, G x → Adm (k := k) fun j => (X j).on (e j (x j)) := fun x g => h.on (wd x g)
  have gs : ∀ x y, G x → G y → G (x ⊔ y) := fun x y g g' => (g.and g').mono fun j c => (D j).sup_mem c.1 c.2
  have v : ∀ x, G x → val (R x) = val (U.cls x) := fun x g =>
    (Λ.val_cls _ (ad x g)).unique ((to_of_tendsto (U.tendsto_val x)).of_near hε
      ((hD.and g).mono fun _ c => (c.1.2 _ c.2).2))
  have m₀ : ∀ x y, G x → G y → x ≤ y → R x ≤ R y := fun x y g g' l =>
    Λ.le_of_mor _ _ (ad x g) (ad y g') (.const M (ad x g) le_rfl
      (h.1.mono fun j c => M.on _ c (OrderHomClass.mono (e j) (l j))))
  have m : ∀ x y, G x → G y → U.cls x ≤ U.cls y → R x ≤ R y := fun x y g g' l =>
    (m₀ _ _ g (gs x y g g') le_sup_left).trans (ValLat.eq_of_le_of_val_le (m₀ _ _ g' (gs x y g g') le_sup_right)
      (by rw [v _ g', v _ (gs x y g g'), SupHomClass.map_sup, sup_eq_right.2 l])).ge
  have ex : ∀ z : N, ∃ x, G x ∧ U.cls x = z := fun z => by
    obtain ⟨a, rfl⟩ := U.surj z
    obtain ⟨x, hx⟩ := ev_choice (p := fun j x => x ∈ D j ∧ ValLat.d1 (a j) x < 1 / ((j : ℝ) + 1)) a
      (hD.mono fun j c => (c.1.ge (Set.mem_univ (a j))) _ (by positivity))
    refine ⟨x, hx.mono fun _ c => c.1, (ValLat.eq_of_d1 (le_antisymm ?_ (ValLat.d1_nonneg _ _))).symm⟩
    exact le_of_tendsto_of_tendsto (U.tendsto_d1 a x) (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left s.le)
      (hx.mono fun _ c => c.2.le)
  choose ρ g₀ hρ using ex
  let red : N →o Λ.W := ⟨fun z => R (ρ z), fun z z' l => m _ _ (g₀ z) (g₀ z') (by rwa [hρ, hρ])⟩
  have rv : ∀ z, val (red z) = val z := fun z => (v _ (g₀ z)).trans (by rw [hρ])
  have rc : ∀ x, G x → red (U.cls x) = R x := fun x g =>
    le_antisymm (m _ _ (g₀ _) g (hρ _).le) (m _ _ g (g₀ _) (hρ _).ge)
  refine ⟨red, rv, rc, fun x y g hc => ?_⟩
  have gx : G x := g.mono fun _ c => c.1
  have gy : G y := g.mono fun _ c => c.2
  have su : red (U.cls x ⊔ U.cls y) = red (U.cls x) ⊔ red (U.cls y) := by
    refine (ValLat.eq_of_le_of_val_le (red.mono.le_map_sup _ _) ?_).symm
    rw [← SupHomClass.map_sup, rc _ gx, rc _ gy, rc _ (gs x y gx gy), ← Λ.cls_add _ _ (ad x gx) (ad y gy)]
    refine le_of_forall_pos_le_add fun c c0 => ?_
    refine (Λ.val_cls _ (ad _ (gs x y gx gy))).le
      ((Λ.val_cls _ ((ad x gx).add M (ad y gy))).add (s.to_const c)) (h.sm.mu C) ?_
    filter_upwards [h.1, wd x gx, wd y gy, hc c c0] with j a b b' u
    have := Ln.low (s.r j) a b b'
    rw [SupHomClass.map_sup, InfHomClass.map_inf] at u
    rw [Pi.sup_apply, SupHomClass.map_sup]
    linarith
  refine ⟨su, ValLat.eq_of_le_of_val_le (red.mono.map_inf_le _ _) ?_⟩
  have e₁ := ValLat.modular (red (U.cls x)) (red (U.cls y))
  have e₂ := ValLat.modular (U.cls x) (U.cls y)
  rw [← su, rv, rv, rv] at e₁
  rw [rv]
  linarith
end Lim

theorem limLaws {A : Arith} {dg : Degree A} {C : ℝ} (M : MorLaws A) (M' : MapLaws A) (Ln : LenLaws dg C)
    (s : Scale) : LimLaws dg s where
  mass Λ := Λ.tendsto_mass M Ln
  cls_congr Λ _ _ := Λ.cls_congr M
  map_cls Λ Λ' _ _ := Λ.map_cls M Ln Λ'
  comap_cls Λ Λ' _ _ := Λ.comap_cls M Ln Λ'
  gc Λ Λ' _ := Λ.gc M Ln Λ'
  rank Λ Λ' _ x y h := Λ.rank M Ln Λ' h x y
  map_one Λ := Λ.map_one M M'
  map_mul Λ Λ' Λ'' _ _ x h h' := Λ.map_mul M M' Ln Λ' Λ'' h h' x
  map_add Λ Λ' _ _ x h h' := Λ.map_add M M' Λ' h h' x
  map_smul Λ Λ' _ _ _ x _ h := Λ.map_smul M M' Λ' h x
  map_zero Λ Λ' := Λ.map_zero M M' Λ'
  map_close Λ Λ' _ _ x _ c := Λ.map_close M M' Λ' c x
  iso Λ Λ' _ _ := Λ.iso M M' Ln Λ'
  ren Λ := Λ.rename_iso M Ln
  off Λ _ _ _ _ b _ _ := Λ.off M Ln b
  defect Λ _ _ φ _ _ := Λ.defect Ln φ
  red Λ := Λ.exists_red M Ln

end HeightLimitLattices
