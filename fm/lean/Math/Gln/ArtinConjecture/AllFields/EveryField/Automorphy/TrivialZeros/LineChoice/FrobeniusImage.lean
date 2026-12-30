import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.LineChoice.Primitivity
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.RetractionPrimitivity
open ArtinSoluble ArtinSoluble.L Filter Topology MC Gal
open ArtinAllFields.EF.Companions₂ (Torus Retr CyclotomicRetraction mods)
open scoped Classical Matrix
variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {B : Base p} {F : Fld E} {X S T : F.Lev} {m : ℕ}
local notation "𝐙" => Multiplicative ℤ_[p]

theorem eventually_le_moduli (l : X ≤ S) (d : S.DeepLE T) : ∀ᶠ T' in mods X S, T ≤ T' := fun S' d' => by
  obtain ⟨T₀, a, v, -⟩ := exists_deepLE_vis_tameKer_ne_top (T := S' ⊔ T) ((sup_le l l).trans d'.le) ⟨le_sup_left, fun w m n => d.2 w (Or.resolve_left m n) fun m => n (d'.le m)⟩
  exact ⟨T₀, Annihilation.deep_trans d' (Annihilation.deepLE_of_isVisibleExtension v), v, fun _ v => le_sup_right.trans (a.le.trans (Annihilation.deepLE_of_isVisibleExtension v).le)⟩

open Lines in
theorem exists_one (S : F.Lev) : ∃ T, S.DeepLE T ∧ ∃ δ ∈ Annihilation.Tm S S T, ∃ z ∈ inertiaOff F.G S.set, δ z = 1 := by
  obtain ⟨l, g, hg, b⟩ := C.Lev.exists_dir_epsKer F.odd F.le S.isLevel
  obtain ⟨q, o, -, -, n, -, ε, -⟩ := chebotarev S.isLevel.1 g.2 Set.countable_empty
  have hw : q.w ∉ S := by simpa using n 1
  have d : q.IsDeep F.G := ⟨o, (o.isFrob.isDeep_iff o.moving.not_mem_pPlaces).2 (ε.trans hg)⟩
  obtain ⟨R, h⟩ := Annihilation.exists_frees (T := S.add q.w) ((C.Lev.isHom_dir l).mono fun _ => .inl) fun z => b (z g hg)
  obtain ⟨δ, d₁, d₂, -, d₃⟩ := h.coord d (S.mem_add_self _) 1 0
  refine ⟨Annihilation.plus (S.add q.w) h.set, ⟨fun _ m => .inl (.inl m), ?_⟩, δ, Annihilation.mem_tm_of_vanishing (sup_idem S).le d₁ fun u hu => d₃ u (.inl hu) (Annihilation.not_prime hw hu),
    inK F.G q.τ, ⟨q.w, hw, by rw [inK_of_mem (K := F.G) d.isTau.1.2]; exact d.isTau.1.1⟩, d₂⟩
  rintro w ((m | ⟨k, hk, rfl⟩) | m) n
  exacts [(n m).elim, d.deep.smul hk, h.deep w m]

theorem exists_dual (S : F.Lev) (m : ℕ) : ∃ T, S.DeepLE T ∧ ∃ (δ : Fin m → _) (z : Fin m → _), ∀ i, δ i ∈ Annihilation.Tm S S T ∧ z i ∈ inertiaOff F.G S.set ∧
    ∀ k, δ i (z k) = if i = k then 1 else 0 := by
  induction m with
  | zero => exact ⟨S, ⟨le_rfl, fun _ a b => (b a).elim⟩, 0, 1, nofun⟩
  | succ m ih =>
    obtain ⟨T, d, δ, z, h⟩ := ih
    obtain ⟨T', d', γ, tm, y, ⟨w, n, i⟩, e⟩ := exists_one T
    refine ⟨T', Annihilation.deep_trans d d', Matrix.vecCons γ δ, Matrix.vecCons y z, Fin.cases
      ⟨Annihilation.mem_tm_of_vanishing (sup_le d.le d.le) tm.1 tm.2.1, ⟨w, fun m => n (d.le m), i⟩, Fin.cases e fun k => ?_⟩
      fun k => ⟨Annihilation.tm_le_tm_of_le d'.le (h k).1, (h k).2.1, Fin.cases ((h k).1.1.unr w n y i) (by simpa using (h k).2.2)⟩⟩
    obtain ⟨a, ⟨w, -, i⟩, e⟩ := h k
    exact tm.2.2 w (not_not.1 fun n => by simpa [e] using a.1.unr w n _ i) _ i

theorem eventually_exists_dual_tame_homs (l : X ≤ S) (d : S.DeepLE T) (m : ℕ) : ∀ᶠ T' in mods X S, ∃ (δ : Fin m → T'.LevelClassGroup →ₜ* 𝐙) (z : Fin m → _), ∀ i,
    Tame T.set T.set (δ i) ∧ z i ∈ inertiaOff F.G T.set ∧ ∀ k, (δ i (T'.toCl (z k))).toAdd = if i = k then 1 else 0 := by
  obtain ⟨T₁, d₁, δ, z, h⟩ := exists_dual T m
  filter_upwards [eventually_le_moduli l (Annihilation.deep_trans d d₁)] with T' l
  choose γ e using fun i => Annihilation.exists_cl (Annihilation.tm_le_tm_of_le l (h i).1).1
  exact ⟨γ, z, fun i => ⟨tame_iff.2 (e i ▸ Annihilation.tm_le_tm_of_le l (h i).1), (h i).2.1, fun k => (congrFun (e i) _).symm.trans ((h i).2.2 k)⟩⟩

variable {I : Subgroup F.G} (cl : IsClosed (I : Set F.G))
include cl

variable (T) in
theorem exists_smul {g} (h : g ∈ I) (c : ℤ_[p]) : ∃ x ∈ I, ∀ f : T.LevelClassGroup →* 𝐙, (f (T.toCl x)).toAdd = c * (f (T.toCl g)).toAdd := by
  let N := I.map T.toCl.toMonoidHom
  have := IsFiniteZpModule.subgroup N (cl.isCompact.image T.toCl.continuous).isClosed
  obtain ⟨i, e⟩ := exists_zpow (⟨_, g, h, rfl⟩ : N)
  obtain ⟨x, m, k⟩ := (i (.ofAdd c)).2
  exact ⟨x, m, fun f => (congrArg f k).trans (e (f.comp N.subtype) _)⟩

variable (T) in
theorem exists_comb {g : Fin m → F.G} (h : ∀ i, g i ∈ I) (c : Fin m → ℤ_[p]) :
    ∃ x ∈ I, ∀ f : T.LevelClassGroup →* 𝐙, (f (T.toCl x)).toAdd = ∑ i, c i * (f (T.toCl (g i))).toAdd := by
  choose x m e using fun i => exists_smul T cl (h i) (c i)
  obtain ⟨y, m, (k : T.toCl y = ∏ i, T.toCl (x i))⟩ := (I.map T.toCl.toMonoidHom).prod_mem (t := .univ) fun i _ => ⟨x i, m i, rfl⟩
  exact ⟨y, m, fun f => by simp only [k, map_prod, toAdd_prod, e]⟩

omit cl in
theorem exists_rel (v : Fin (m + 1) → Fin m → ℤ_[p]) : ∃ (c : _ → ℤ_[p]) (j : _), c j = 1 ∧ ∀ k, ∑ i, c i * v i k = 0 := by
  obtain ⟨a, z, i, ne⟩ := (Fintype.not_linearIndependent_iff (R := ℤ_[p]) (v := v)).1 fun h => by simpa using h.fintype_card_le_finrank
  obtain ⟨j, h⟩ := Finite.exists_max (‖a ·‖)
  replace ne : a j ≠ 0 := norm_pos_iff.1 ((norm_pos_iff.2 ne).trans_le (h i))
  have dv (i) : ∃ c, a j * c = a i := ⟨⟨a i / a j, by rw [norm_div]; exact div_le_one_of_le₀ (h i) (norm_nonneg _)⟩,
    Subtype.ext (mul_div_cancel₀ (a i : ℚ_[p]) (PadicInt.coe_ne_zero.2 ne))⟩
  choose c e using dv
  exact ⟨c, j, (mul_eq_left₀ ne).1 (e j), fun k => mul_left_cancel₀ ne (by simpa [Finset.mul_sum, ← mul_assoc, e] using congrFun z k)⟩

variable [Fact (7 ≤ p)] [B.Over F.G] {u : B.PrimesAboveP F.K} (𝒯 : Torus u.K) (fx : IsFixedField F.G) (sub : inertiaOff F.G S.set ⊆ I)
include fx sub

theorem eventually_exists_retraction_open_image (e : Fin m → 𝒯.G) : ∀ᶠ T in mods (wildLev F) S, ∃ (r : CyclotomicRetraction 𝒯 (wildLev F) S T) (c : ℤ_[p]), c ≠ 0 ∧
    ∀ i, ∃ g ∈ I, ∀ f : 𝒯.G →* 𝐙, (f (r.1.φ (T.toCl g))).toAdd = c * (f (e i)).toAdd := by
  have wl : wildLev F ≤ S := S.isLevel.2
  obtain ⟨T₀, r, d, -, eq, w, n, g, hg, ne⟩ := EF.Companions₂.extendsLogCyclotomic_dee₂ (𝒯 := 𝒯) (S := S) fx
  filter_upwards [eventually_le_moduli wl d, eventually_exists_dual_tame_homs wl d m]
  rintro T l ⟨δ, z, h⟩
  choose pw hw using exists_zpow (G := 𝒯.G)
  rw [← eq] at ne
  generalize hx : r.φ (T₀.toCl g) = x at ne
  let b : T.LevelClassGroup →* 𝒯.G := ∏ i, ((pw (pw (e i) (𝒯.d x) / pw x (𝒯.d (e i)))).comp (δ i)).toMonoidHom
  have hb (f : 𝒯.G →* 𝐙) (y) : (f (b y)).toAdd = ∑ i, (δ i y).toAdd * ((𝒯.d x).toAdd * (f (e i)).toAdd - (𝒯.d (e i)).toAdd * (f x).toAdd) := by simp [b, hw]
  refine ⟨move ⟨⟨r.φ.comp (low l), by simpa [low_toCl] using r.here, by simpa [low_toCl] using r.away.1, nofun⟩, by simpa [low_toCl] using eq⟩ ⟨b, IsFiniteZpModule.continuous _⟩
    (fun w m g k => show b _ = 1 by simp [b, fun i => (h i).1.1 w (T₀.isLevel.2 m) g k]) fun y => toAdd_eq_zero.1 ((hb _ y).trans (by simp [mul_comm])), (𝒯.d x).toAdd, ne, fun i => ?_⟩
  obtain ⟨y, m, hy⟩ := exists_smul T cl (sub ⟨w, n, hg⟩) (𝒯.d (e i)).toAdd
  obtain ⟨v, nv, hv⟩ := (h i).2.1
  have kill {w} {g : F.G} (n : w ∉ T₀) (m : ↑g ∈ w.I) : T₀.toCl g = 1 := (QuotientGroup.eq_one_iff g).2 (Subgroup.mem_sInf.2 fun U h => h.2.2.2 w n m)
  have g0 (i) : δ i (T.toCl g) = 1 := (h i).1.2 w (not_not.1 fun n => ne (by rw [← hx, kill n hg, map_one, map_one])) g hg
  refine ⟨z i * y, mul_mem (sub ⟨v, fun m => nv (d.le m), hv⟩) m, fun f => ?_⟩
  change (f.comp (b * (r.φ.comp (low l)).toMonoidHom) (T.toCl (z i * y))).toAdd = _
  rw [map_mul, map_mul, toAdd_mul, hy]
  simp [hb, low_toCl, kill nv hv, g0, hx, fun i => (h i).2.2]

theorem eventually_exists_retraction_tame_eq_one (f : F.G) : ∀ᶠ T in mods (wildLev F) S, ∃ᶠ r : CyclotomicRetraction 𝒯 (wildLev F) S T in residual _, ∃ lam : T.LevelClassGroup →ₜ* 𝐙, Tame S.set S.set lam ∧
    ∀ᶠ e : ℕ in atTop, ∃ h ∈ I, r.1.φ (T.toCl (f ^ p ^ e * h)) = 1 ∧ (lam (T.toCl (f ^ p ^ e * h))).toAdd = 1 := by
  obtain ⟨m, e, ℓ, du, inj⟩ : ∃ (m : ℕ) (e : Fin m → 𝒯.G) (ℓ : Fin m → 𝒯.G →* 𝐙), (∀ i k, (ℓ k (e i)).toAdd = (1 : Matrix _ _ ℤ_[p]) i k) ∧
      ∀ g, (∀ k, (ℓ k g).toAdd = 0) → g = 1 := by
    obtain ⟨m, ⟨e⟩⟩ := IsFiniteZpModule.exists_basis (p := p) 𝒯.G
    exact ⟨m, fun i => e.symm (.ofAdd ((1 : Matrix _ _ ℤ_[p]) i)), fun k => (IsFiniteZpModule.coord k).toMonoidHom.comp e.toMonoidHom,
      fun i k => congrFun (e.apply_symm_apply _) k, fun g h => (map_eq_one_iff e e.injective).1 (funext h)⟩
  filter_upwards [eventually_exists_retraction_open_image cl 𝒯 fx sub e, eventually_exists_dual_tame_homs (X := wildLev F) (S := S) S.isLevel.2 ⟨le_rfl, fun _ a b => (b a).elim⟩ (m + 1)]
  rintro T ⟨r, c, ne, H⟩ ⟨δ, z, hz⟩
  choose g mg hg using H
  let M (r : CyclotomicRetraction 𝒯 (wildLev F) S T) : Matrix _ _ ℤ_[p] := .of fun i k => (ℓ k (r.1.φ (T.toCl (g i)))).toAdd
  have cM : Continuous M := continuous_matrix fun i k => (IsFiniteZpModule.continuous (ℓ k)).comp (continuous_φ _)
  refine frequently_iff.2 fun {s} hs => ?_
  obtain ⟨r, ms, (ne : (M r).det ≠ 0)⟩ := (dense_of_mem_residual hs).exists_mem_open (isOpen_ne (x := 0) |>.preimage cM.matrix_det)
    ⟨r, by simp [show M r = c • 1 from Matrix.ext fun i k => by simp [M, hg, du], ne]⟩
  obtain ⟨a, j, one, rel⟩ := exists_rel fun i k => (ℓ k (r.1.φ (T.toCl (z i)))).toAdd
  obtain ⟨h₀, m₀, e₀⟩ := exists_comb T cl (fun i => sub (hz i).2.1) a
  refine ⟨r, ms, δ j, (hz j).1, (eventually_ge_atTop (M r).det.valuation).mono fun n l => ?_⟩
  obtain ⟨t, ht⟩ : (M r).det ∣ p ^ n := (PadicInt.unitCoeff_spec ne).dvd.trans (Units.mul_left_dvd.2 (pow_dvd_pow _ l))
  obtain ⟨b, hb⟩ : ∃ b, b ᵥ* M r = fun k => -(p ^ n * (ℓ k (r.1.φ (T.toCl f))).toAdd) := ⟨(fun k => -(t * (ℓ k (r.1.φ (T.toCl f))).toAdd)) ᵥ* (M r).adjugate, by
    ext1 k; simp [Matrix.adjugate_mul, Matrix.vecMul_smul, ht, mul_assoc]⟩
  obtain ⟨h₁, m₁, e₁⟩ := exists_comb T cl mg b
  obtain ⟨h₂, m₂, e₂⟩ := exists_smul T cl m₀ (1 - (δ j (T.toCl (f ^ p ^ n * h₁))).toAdd)
  refine ⟨h₁ * h₂, mul_mem m₁ m₂, inj _ fun k => ?_, ?_⟩
  · have a : (ℓ k (r.1.φ (T.toCl h₁))).toAdd = _ := (e₁ ((ℓ k).comp r.1.φ.toMonoidHom)).trans (congrFun hb k)
    have b : (ℓ k (r.1.φ (T.toCl h₂))).toAdd = 0 := (e₂ ((ℓ k).comp r.1.φ.toMonoidHom)).trans (mul_eq_zero_of_right _ ((e₀ _).trans (rel k)))
    simp [a, b]
  · have : (δ j (T.toCl h₂)).toAdd = _ := e₂ (δ j).toMonoidHom
    rw [← mul_assoc, map_mul, map_mul, toAdd_mul, this, e₀]
    simp [(hz j).2.2, one]

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.RetractionPrimitivity
