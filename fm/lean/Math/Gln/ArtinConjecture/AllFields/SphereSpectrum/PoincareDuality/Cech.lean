import Gln.ArtinConjecture.AllFields.SphereSpectrum.PoincareDuality.Cells
import Gln.ArtinConjecture.AllFields.SphereSpectrum.PoincareDuality.FreeComplexMaps
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.TensorProduct
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Function
open scoped Classical TensorProduct
open ArtinSoluble.Z.K hiding ExactAt cob
namespace ArtinAllFields.SphereSpectrum.PoincareDuality₃
open Ch
variable {p : ℕ} [Fact p.Prime] {P Q J Y : Type} [Group P] [Group Q] [MulAction P J] [MulAction P Y] [TopologicalSpace Y] [ContinuousConstSMul P Y]
  {x : SimplexObject J (.id P)} {τ : List J}

variable (p) in
def sg : ℕ → ZMod p
  | 0 => -1
  | n + 1 => (-1) ^ (n + 1) * sg n

theorem sign_ne_zero₃ (n) : sg p n ≠ 0 := by induction n <;> simp [sg, *]

variable (p) in
def vx (x : SimplexObject J (.id P)) (τ : List J) : (simplex p P J).FamilyChains x := (simplex p P J).of x τ (sg p τ.length)

@[simp] theorem vx_nil_eq_zero : vx p x [] = 0 := Sys.of_nil

theorem simplex_of_eq_smul_generator (l : τ ⊆ x.l) (a) : (simplex p P J).of x τ a = (a / sg p τ.length) • vx p x τ := by
  refine .trans ?_ ((((simplex p P J).sys x).isCo_of.lin τ).smul _ _ (simplex_sub.2 (.inl l)))
  simp [sign_ne_zero₃]

theorem d_simplex_generator (l : τ ⊆ x.l) : d (vx p x τ) = (-1 : ZMod p) ^ τ.length • cob (vx p x) τ := by
  rw [vx, Fam.d_of (by simp [l]), ← cob_smul]
  exact cob_congr fun t s e => by simp [simplex_of_eq_smul_generator (List.Subset.trans s l), ← e, sg, sign_ne_zero₃]

theorem push_simplex_generator {y} (φ : x ⟶ y) (l : τ ⊆ x.l) : (simplex p P J).push φ (vx p x τ) = vx p y (τ.map (φ.g • ·)) := by
  rw [vx, Fam.push_of _ (by simp [l])]; simp [vx]

theorem sub_hom {y} (φ : x ⟶ y) (l : τ ⊆ x.l) : τ.map (φ.g • ·) ⊆ y.l := List.forall_mem_map.2 fun j m => φ.sub j (l m)

@[elab_as_elim] theorem simplex_chain_induction {R : (simplex p P J).FamilyChains x → Prop} (of : ∀ τ ⊆ x.l, R (vx p x τ)) (add : ∀ a b, R a → R b → R (a + b)) (z) : R z := by
  have zero : R 0 := by simpa using of []
  refine Fam.ind zero (fun τ _ a m => ?_) add z
  obtain l | rfl := simplex_sub.1 m
  · obtain ⟨n, e⟩ := ZMod.natCast_zmod_surjective (a / sg p τ.length)
    rw [simplex_of_eq_smul_generator l, ← e, Nat.cast_smul_eq_nsmul]
    exact AddSubmonoid.nsmul_mem ⟨⟨{z | R z}, add _ _⟩, zero⟩ (of τ l) n
  · simpa

theorem exists_desc {M : Type} [AddCommGroup M] [Module (ZMod p) M] (x) (η : List J → M) (nil : η [] = 0) :
    ∃ f : (simplex p P J).FamilyChains x →ₗ[ZMod p] M, ∀ τ ⊆ x.l, f (vx p x τ) = η τ := by
  have : (simplex p P J).IsCo x fun τ a => (a / sg p τ.length) • η τ := ⟨by simp [nil], by simp [add_div, add_smul], by simp +contextual⟩
  exact ⟨_, fun τ l => (this.desc_of (by simp [l])).trans (by simp [sign_ne_zero₃])⟩

theorem simplex_free (fr : List J → P) (h : ∀ g τ, τ ≠ [] → fr (τ.map (g • ·)) = g * fr τ) : (simplex p P J).cx.Free := by
  refine ⟨{x : SimplexObject J (.id P) // fr x.l = 1}, (·.1), fun x => vx p x.1 x.1.l, fun x => ⟨x.1.l.length - 1, Sys.of_mem (by simp)⟩, fun y => ?_⟩
  simp only [push_simplex_generator _ (List.Subset.refl _)]
  constructor
  · obtain ⟨f, e⟩ := exists_desc (p := p) y (fun τ => if τ = [] then 0 else Finsupp.single τ (1 : ZMod p)) (by simp)
    refine LinearIndependent.of_comp f ?_
    simp only [comp_def, e _ (sub_hom _ (List.Subset.refl _)), List.map_eq_nil_iff, SimplexObject.ne, if_false]
    refine (Finsupp.linearIndependent_single_one (ZMod p) (List J)).comp _ ?_
    rintro ⟨⟨⟨s, n⟩, a⟩, g, _⟩ ⟨⟨⟨t, m⟩, b⟩, g', _⟩ e
    dsimp only at a b e
    obtain rfl : g = g' := by simpa [h, n, m, a, b] using congrArg fr e
    obtain rfl := (MulAction.injective g).list_map e
    rfl
  · refine simplex_chain_induction (fun τ l => ?_) fun _ _ ⟨a, e⟩ ⟨b, f⟩ => ⟨a + b, by simp [e, f]⟩
    by_cases n : τ = []
    · exact ⟨0, by simp [n]⟩
    exact ⟨.single ⟨⟨⟨τ.map ((fr τ)⁻¹ • ·), by simpa⟩, by simp [h, n]⟩, fr τ, by simpa using! l⟩ 1, by simp [comp_def]⟩

theorem aug_isCocycle : (simplex p P J).IsCocycle (.const _ (ZMod p)) 0 fun _ _ a => a :=
  ⟨⟨by simp, by simp, by simp⟩, fun _ s l _ _ => by obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 l; simp [cob_cons]⟩

theorem augmentation_quasiIso (x) : IsQuasiIsomorphism (N := (Cx.one p _).M x) ((simplex p P J).ev (C := fun _ => ZMod p) 0 (fun _ _ a => a) x) := by
  obtain ⟨j, m⟩ := List.exists_mem_of_ne_nil _ x.ne
  have e (τ) (l : τ ⊆ x.l) : (simplex p P J).ev (C := fun _ => ZMod p) 0 (fun _ _ a => a) x (vx p x τ) = if τ.length = 1 then 1 else 0 := by
    rw [vx, aug_isCocycle.ev_of (by simp [l])]; simp +contextual [sg]
  generalize (simplex p P J).ev (C := fun _ => ZMod p) 0 (fun _ _ a => a) x = ε at e
  obtain ⟨H, h⟩ := exists_desc (p := p) x (fun τ => if τ = [] then 0 else (-1 : ZMod p) ^ (τ.length + 1) • vx p x (j :: τ)) (by simp)
  have : ∀ z, d (H z) + H (d z) + ε z • vx p x [j] = z := by
    refine simplex_chain_induction (fun τ l => ?_) fun _ _ a b => by simp only [map_add, add_smul]; linear_combination (norm := abel) a + b
    by_cases n : τ = []
    · simp [n]
    rw [h τ l, if_neg n, Sys.d_smul, d_simplex_generator (by simp [m, l]), d_simplex_generator l, e τ l, map_smul, map_cob]
    split_ifs with o
    · obtain ⟨i, rfl⟩ := List.length_eq_one_iff.1 o
      simp [cob_cons]
    · rw [cob_congr (s := τ) (c' := fun t => (-1 : ZMod p) ^ τ.length • vx p x (j :: t)) fun t s e => by
        rw [h t (List.Subset.trans s l), e, if_neg (by rintro rfl; exact o e.symm)]]
      simp [cob_smul, smul_smul, ← mul_pow, cob_cons]
  exact ⟨fun z _ a (b : (0 : ZMod p) = ε z) => ⟨H z, by simpa [a, ← b] using this z⟩, fun (r : ZMod p) _ => ⟨r • vx p x [j], 0,
    by simp [d_simplex_generator, m, cob_cons], show ε _ = r + 0 by simp [e, m]⟩⟩

variable {q : P →* Q} {T X : Cx p (SingleObj Q)} {S X' : Cx p (SimplexObject J (.id P))} (β : (simplex p P J).cx.Tens (T.comap (SimplexObject.to J _ q)) S) {C : Cover P J Y}

def tg (x) (τ : List J) : Sp T →ₗ[ZMod p] S.M x := β.mul x (vx p x τ)

@[simp] theorem tg_nil_eq_zero : tg β x [] = 0 := by simp [tg]

theorem tensor_generator_mem_degree {t n} (m : t ∈ DifferentialGrading.X n) : tg β x τ t ∈ DifferentialGrading.X (τ.length - 1 + n) := β.deg x (Sys.of_mem (by simp)) m

theorem map_tensor_generator {y} (φ : x ⟶ y) (l : τ ⊆ x.l) (t) : S.map φ (tg β x τ t) = tg β y (τ.map (φ.g • ·)) (mv T (q φ.g) t) := by
  rw [tg, β.nat, tg, ← push_simplex_generator φ l]

@[elab_as_elim] theorem tg_induction {R : S.M x → Prop} (of : ∀ τ ⊆ x.l, ∀ n, ∀ t ∈ DifferentialGrading.X n, R (tg β x τ t)) (add : ∀ a b, R a → R b → R (a + b)) (z) : R z :=
  β.ind (fun _ n a _ t m => simplex_chain_induction (R := fun a => R (β.mul x a t)) (fun τ l => of τ l n t m) (by simp +contextual [add]) a) add z

variable {e : ℤ} {h : ∀ x, S.M x → (C.dg p).cx.M x}

theorem val_d (n : IsNat (𝟭 _) S (C.dg p).cx e h) (l : τ ⊆ x.l) (t y) : C.val x y (h x (d (tg β x τ t))) =
    (-1) ^ τ.length * (cob (fun τ => C.val x y (h x (tg β x τ t))) τ - C.val x y (h x (tg β x τ (d t)))) := by
  obtain ⟨f, hf⟩ : ∃ f : S.M x →ₗ[ZMod p] ZMod p, ∀ z, C.val x y (h x z) = f z := ⟨C.val x y ∘ₗ n.lm x, fun _ => rfl⟩
  have := map_cob (f ∘ₗ (β.mul x).flip t) (vx p x) τ
  simp only [LinearMap.comp_apply, LinearMap.flip_apply] at this
  simp only [hf, tg]
  rw [β.d_mul x (m := τ.length - 1) (x := vx p x τ) t (Sys.of_mem (by simp)), d_simplex_generator l, zmod_units_smul p]
  simp [this, Int.negOnePow_sub]; ring

variable (h) in
def IsCechCurrying (F : Sp T →+ List J → Y → ZMod p) : Prop := ∀ x, ∀ τ ⊆ x.l, ∀ y, C.MemAllCells x.l y → ∀ t, C.val x y (h x (tg β x τ t)) = F t τ y

theorem IsCechCurrying.d {F} (c : IsCechCurrying β h F) (n : IsNat (𝟭 _) S (C.dg p).cx e h) (l : τ ⊆ x.l) {y} (o : C.MemAllCells x.l y) (t) :
    C.val x y (h x (d (tg β x τ t))) = (-1) ^ τ.length * (cob (F t · y) τ - F (d t) τ y) := by
  rw [val_d β n l, c x τ l y o, cob_congr fun s m _ => c x s (List.Subset.trans m l) y o t]

theorem exists_toCech_and_cur (n : IsNat (𝟭 _) S (C.dg p).cx e h) : ∃ F, ToCech q F ∧ IsCechCurrying β h F := by
  obtain ⟨F, nil, hF⟩ : ∃ F : Sp T →+ List J → Y → ZMod p, (∀ t y, F t [] y = 0) ∧ ∀ x t y, F t x.l y = C.val x y (h x (tg β x x.l t)) :=
    ⟨.mk' (fun t τ y => if n : τ = [] then 0 else C.val ⟨τ, n⟩ y (h _ (tg β _ τ t))) fun _ _ => by ext τ y; by_cases e : τ = [] <;> simp [e, n.add],
      by simp, fun x _ _ => dif_neg x.ne⟩
  have key (x : SimplexObject J (.id P)) (g : P) (τ : List J) (l : τ.map (g • ·) ⊆ x.l) (y) (o : C.MemAllCells x.l y) (t) :
      C.val x y (h x (tg β x (τ.map (g • ·)) (mv T (q g) t))) = F t τ (g⁻¹ • y) := by
    by_cases z : τ = []
    · simp [z, nil, n.map_zero]
    let φ : ⟨τ, z⟩ ⟶ x := ⟨g, List.forall_mem_map.1 l⟩
    rw [hF ⟨τ, z⟩, ← map_tensor_generator β φ (List.Subset.refl _), n.nat]; exact o.val φ _
  have off (t τ y) (o : ¬ C.MemAllCells τ y) : F t τ y = 0 := (hF ⟨τ, by rintro rfl; simp [Cover.MemAllCells] at o⟩ t y).trans ((h _ _).2.2 y o)
  refine ⟨F, ⟨nil, fun t τ => ?_, fun g t τ y => ?_⟩, fun x => by simpa only [one_smul, List.map_id', map_one, inv_one, one_mv] using key x 1⟩ <;> by_cases z : τ = []
  · exact .of_constant _ (by simp [z, nil])
  · rw [funext (hF ⟨τ, z⟩ t)]; exact (h _ _).2.1
  · simp [z, nil]
  · by_cases o : C.MemAllCells τ y
    · rw [hF ⟨τ, z⟩, ← key ⟨τ, z⟩ g _ (by simp [comp_def]) y o]; simp [comp_def]
    · rw [off _ _ _ o, off]
      exact fun k => o fun j m => by simpa using C.smul g _ _ (k _ (List.mem_map_of_mem m))

theorem exists_uncurry {F} (c : ToCech q F) (r : ℕ → ZMod p) (e) : ∃ h : ∀ x, S.M x → (C.dg p).cx.M x, IsNat (𝟭 _) S (C.dg p).cx e h ∧
    ∀ x, ∀ τ ⊆ x.l, ∀ y, C.MemAllCells x.l y → ∀ n, ∀ t ∈ DifferentialGrading.X n,
      C.val x y (h x (tg β x τ t)) = if n = 1 - τ.length - e then r τ.length * F t τ y else 0 := by
  have dg := T.isDG (SingleObj.star Q)
  have this (x) : ∃ h : S.M x →ₗ[ZMod p] (C.dg p).cx.M x, ∀ τ ⊆ x.l, ∀ y, C.MemAllCells x.l y → ∀ n, ∀ t ∈ DifferentialGrading.X n,
      C.val x y (h (tg β x τ t)) = if n = 1 - τ.length - e then r τ.length * F t τ y else 0 := by
    obtain ⟨k, hk⟩ : ∃ k : List J → Sp T →+ (C.dg p).cx.M x, ∀ y, C.MemAllCells x.l y → ∀ τ t, C.val x y (k τ t) = F t τ y :=
      ⟨fun τ => .mk' (G := C.sec p x.l) (fun t => C.cut x.l _ (c.lc t τ)) fun _ _ => C.ext fun y o => by simp [o.cut], fun y o _ _ => if_pos o⟩
    obtain ⟨f, hf⟩ := exists_desc (p := p) x (fun τ => r τ.length • (k τ).toZModLinearMap p ∘ₗ dg.part (1 - τ.length - e))
      (LinearMap.ext fun t => C.val_ext fun y o => by simp [hk y o, c.nil])
    refine ⟨(β.isTensorProduct x).lift f, fun τ l y o n t m => ?_⟩
    rw [tg, IsTensorProduct.lift_eq, hf τ l]
    split_ifs with z <;> simp [hk y o, dg.part_apply _ m, z]
  choose h k using this
  refine ⟨fun x => h x, ⟨by simp, fun x n z m => ?_, fun {x x'} φ => tg_induction β (fun τ l n t m => C.val_ext (x := x') fun y o => ?_)
    fun _ _ a b => by simp only [map_add, a, b]⟩, k⟩
  · refine Dg.mem_complex_degree_iff.2 (or_iff_not_imp_left.2 fun ne => ?_)
    rw [← (S.isDG x).part_self m]
    refine tg_induction β (R := fun z => h x ((S.isDG x).part n z) = 0) (fun τ l i t m => ?_) (by simp +contextual) z
    rw [IsDifferentialGraded.part_apply _ _ (tensor_generator_mem_degree β m)]
    split_ifs
    exacts [C.val_ext fun y o => by rw [k x τ l y o i t m, if_neg (by omega), map_zero], map_zero _]
  · refine .trans ?_ ((o.val φ _).trans (k x τ l _ (o.hom φ) n t m)).symm
    rw [map_tensor_generator β φ l, k _ _ (sub_hom φ l) y o _ _ ((T.isHom _).deg m), c.eqv]
    simp [comp_def]

variable (β' : (simplex p P J).cx.Tens (X.comap (SimplexObject.to J _ q)) X') {c : ∀ x, X'.M x → (C.dg p).cx.M x} {Θ : Sp X →+ List J → Y → ZMod p} {D : ℤ}

theorem exists_one_tensor {g : Sp T → Sp X} (m : IsMap (𝟭 _) T X e fun _ => g) :
    ∃ g' : ∀ x, S.M x → X'.M x, IsMap (𝟭 _) S X' e g' ∧ ∀ x a t, g' x (β.mul x a t) = β'.mul x a (g t) :=
  β.exists_tensor β' (g := fun _ => g) (.id _) (isMap_comap.2 ((IsMap.comap T (SimplexObject.to J _ q)).comp m))

variable (lim : IsLimit q C.Z D Θ) (hΘ : ToCech q Θ) (cur : IsCechCurrying β' c Θ) (fr : T.Free) (su : Surjective q)
include lim hΘ cur fr su

theorem IsLimit.surj (mc : IsMap (𝟭 _) X' (C.dg p).cx (-D) c) (m : IsMap (𝟭 _) S (C.dg p).cx e h) :
    ∃ (g : Sp T → Sp X) (g' : ∀ x, S.M x → X'.M x), IsMap (𝟭 _) T X (e + D) (fun _ => g) ∧ IsMap (𝟭 _) S X' (e + D) g' ∧
      (∀ x a t, g' x (β.mul x a t) = β'.mul x a (g t)) ∧ Null (𝟭 _) S (C.dg p).cx e fun x z => h x z - c x (g' x z) := by
  obtain ⟨F, hF, cF⟩ := exists_toCech_and_cur β m.1
  obtain ⟨G, H, nG, hH, dG, r⟩ := lim.lift hΘ C.smul fr su (-1) (e + D - 1) 0 (fun _ _ _ => zero_mem _) (by simp) (by simp) hF fun t τ y o => by
    by_cases n : τ = []
    · simp [n, hF.nil]
    simpa [← m.comm, sub_eq_zero] using cF.d β (x := ⟨τ, n⟩) m.1 (List.Subset.refl _) o t
  have mG : IsMap (𝟭 _) T X (e + D) fun _ => G := ⟨by rwa [sub_add_cancel] at nG, fun _ (t : Sp T) => show d (G t) = G (d t) by simpa [add_neg_eq_zero] using dG t⟩
  obtain ⟨g, mg, hg⟩ := exists_one_tensor β β' mG
  obtain ⟨k, nk, hk⟩ := exists_uncurry β (C := C) hH ((-1) ^ ·) (e + 1)
  refine ⟨G, g, mG, mg, hg, k, nk, fun x => ?_⟩
  simp only [Dg.groupDiagram_complex_d_eq_zero, zero_add]
  refine tg_induction β (fun τ l n t mt => ?_) fun _ _ a b => by rw [m.add, mg.add, mc.add, map_add, nk.add, ← a, ← b]; abel
  by_cases z : τ.length - 1 + n + e = 0
  · refine C.val_ext (x := x) fun y o => ?_
    rw [val_d β nk l, map_sub, cF x τ l y o, hk x τ l y o _ _ ((T.isDG _).d_mem mt), if_pos (by omega),
      cob_congr (c' := fun s => -(-1) ^ τ.length * H t s y), cob_mul, show g x (tg β x τ t) = tg β' x τ (G t) from hg .., cur x τ l y o,
      ← r n t mt τ y (fun j m => o j (l m)) (by omega)]
    · obtain s | s := neg_one_pow_eq_or (ZMod p) τ.length <;> simp only [s] <;> push_cast <;> ring
    · intro s a b
      rw [hk x s (List.Subset.trans a l) y o n t mt, if_pos (by omega), ← b]; ring
  · have := tensor_generator_mem_degree β (x := x) (τ := τ) mt
    exact ((Dg.mem_complex_degree_iff.1 ((m.sub (mg.comp mc)).deg x this)).resolve_left z).trans
      ((Dg.mem_complex_degree_iff.1 (nk.deg x ((S.isDG x).d_mem this))).resolve_left (by omega)).symm

theorem IsLimit.inj {g : Sp T → Sp X} {g' : ∀ x, S.M x → X'.M x} {n} (m : IsMap (𝟭 _) T X e fun _ => g)
    (hg : ∀ x a t, g' x (β.mul x a t) = β'.mul x a (g t)) (z : Null (𝟭 _) S (C.dg p).cx n fun x z => c x (g' x z)) : Null (𝟭 _) T X e fun _ => g := by
  obtain ⟨k, nk, hk⟩ := z
  obtain ⟨F, hF, cF⟩ := exists_toCech_and_cur β nk
  obtain ⟨G, -, nG, -, dG, -⟩ := lim.lift hΘ C.smul fr su 1 e (.mk' g (m.add (SingleObj.star Q))) (m.deg (SingleObj.star Q))
    (m.nat (i := SingleObj.star Q) (j := SingleObj.star Q)) (fun t => (m.comm (SingleObj.star Q) t).trans (one_smul ..).symm)
    (F := .mk' (fun t τ y => (-1) ^ (τ.length + 1) * F t τ y) fun _ _ => by ext; simp [mul_add])
    ⟨by simp [hF.nil], fun t τ => (IsLocallyConstant.const _).mul (hF.lc t τ), by simp [hF.eqv]⟩ fun t τ y o => by
      by_cases n : τ = []
      · simp [n, hF.nil, hΘ.nil]
      have a := (congrArg (C.val ⟨τ, n⟩ y) ((hk _ _).trans (zero_add _))).trans (cF.d β (x := ⟨τ, n⟩) nk (List.Subset.refl _) o t)
      simp only [AddMonoidHom.mk'_apply, tg, hg] at a ⊢
      rw [(cur ⟨τ, n⟩ τ (List.Subset.refl _) y o (g t)).symm.trans a,
        cob_congr (c := fun s => (-1) ^ (s.length + 1) * F t s y) (c' := fun s => (-1) ^ τ.length * F t s y) (by simp +contextual), cob_mul]
      push_cast; ring
  exact ⟨_, nG, fun _ (t : Sp T) => show g t = d (G t) + G (d t) by simpa using (dG t).symm⟩

end ArtinAllFields.SphereSpectrum.PoincareDuality₃
