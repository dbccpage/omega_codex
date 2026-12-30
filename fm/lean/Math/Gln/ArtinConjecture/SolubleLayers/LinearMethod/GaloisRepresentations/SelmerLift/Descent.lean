import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.MainRepresentation.OfComplexes
noncomputable section
namespace ArtinSoluble.L.Rep.SelmerComparison
open ArtinSoluble.R R.Setting R.Bounds LinearMap TensorProduct Function
variable {A : Type} [CommRing A]

section
variable {G ι : Type} [Group G] [Preorder ι] (X : Cplx A G ι) (T : Dir ι) (H : Subgroup G) (L : ι)
def Desc : Prop := ∀ x y, X.d1.app L x = 0 → X.d0.lim T y = X.C1.of T L x → (∀ g ∈ H, X.C0.limρ T g y = y) →
  ∃ a, X.d0.app L a = x ∧ X.C0.of T L a = y

def Emb : Prop := ∀ a, X.d0.app L a = 0 → X.C0.of T L a = 0 → a = 0

variable {X T H L}
theorem Emb.eq (h : Emb X T L) {a b} (h1 : X.d0.app L a = X.d0.app L b) (h2 : X.C0.of T L a = X.C0.of T L b) : a = b :=
  sub_eq_zero.1 (h _ (by simp [h1]) (by simp [h2]))

variable {E' E E'' : Type} [AddCommGroup E] [Module A E] [AddCommGroup E'] [Module A E'] [AddCommGroup E''] [Module A E'']
  (hL : L ∈ T.set)
include hL
theorem coeff_of (M : R.Sys A G ι) (f : E →ₗ[A] E') (x) :
    (coeff M f).lim T ((M.tensor E).of T L x) = (M.tensor E').of T L (f.lTensor _ x) := (coeff M f).lim_of hL x

theorem Emb.map (h : Emb (X.tensor E') T L) (f : E →ₗ[A] E') {a} (h1 : (X.d0.app L).rTensor E a = 0)
    (h2 : (X.C0.tensor E).of T L a = 0) : f.lTensor _ a = 0 :=
  h _ ((rl _ _ _).trans (by rw [h1, map_zero])) ((coeff_of hL _ _ _).symm.trans (by rw [h2, map_zero]))

theorem Emb.finsupp (h : Emb (X.tensor E) T L) (σ : Type) : Emb (X.tensor (σ →₀ E)) T L := fun a h1 h2 => by
  classical
  exact (finsuppRight A A (X.C0.obj L) E σ).map_eq_zero_iff.1
    (Finsupp.ext fun i => (finsuppRight_apply _ _).trans (h.map hL _ h1 h2))

variable [∀ L, Module.Flat A (X.C0.obj L)] {i : E' →ₗ[A] E} (hi : Injective i)
include hi
theorem Emb.sub (h : Emb (X.tensor E) T L) : Emb (X.tensor E') T L := fun _ h1 h2 =>
  (LinearMap.map_eq_zero_iff _ (Module.Flat.lTensor_preserves_injective_linearMap i hi)).1 (h.map hL i h1 h2)

variable [∀ L, Module.Flat A (X.C1.obj L)] [∀ L, Module.Flat A (X.C2.obj L)] {π : E →ₗ[A] E''} (ex : Exact i π) (hπ : Surjective π)
  (fix : ∀ g ∈ H, ∀ x, X.C0.ρ L g x = x)
include ex hπ fix

theorem Desc.lift (h : Desc (X.tensor E') T H L) {x y} (h1 : (X.d1.app L).rTensor E x = 0)
    (h2 : (X.d0.tensor E).lim T y = (X.C1.tensor E).of T L x) (h3 : ∀ g ∈ H, (X.C0.tensor E).limρ T g y = y) {b}
    (b1 : (X.d0.app L).rTensor E'' b = π.lTensor _ x) (b2 : (X.C0.tensor E'').of T L b = (coeff X.C0 π).lim T y) :
    ∃ a, ((X.d0.app L).rTensor E a = x ∧ (X.C0.tensor E).of T L a = y) ∧ π.lTensor _ a = b := by
  obtain ⟨b, rfl⟩ := lTensor_surjective _ hπ b
  obtain ⟨x', hx⟩ := (lTensor_exact _ ex hπ (x - (X.d0.app L).rTensor E b)).1 (by rw [map_sub, ← rl, b1, sub_self])
  obtain ⟨y', hy⟩ := ((coeff X.C0 i).lim_exact (coeff X.C0 π) (fun _ => lTensor_exact _ ex hπ) (y - (X.C0.tensor E).of T L b)).1
    (by rw [map_sub, coeff_of hL, b2, sub_self])
  have inj (M : Type) [AddCommGroup M] [Module A M] [Module.Flat A M] := Module.Flat.lTensor_preserves_injective_linearMap (M := M) i hi
  have k1 : (X.d1.app L).rTensor E' x' = 0 := inj _ (by
    rw [← rl, hx, map_sub, h1, map_zero, sub_eq_zero]; exact ((X.tensor E).dd b).symm)
  have k2 : (X.d0.tensor E').lim T y' = (X.C1.tensor E').of T L x' := (coeff X.C1 i).lim_injective (fun _ => inj _) (by
    rw [← coeff_lim, hy, coeff_of hL, hx, map_sub, map_sub, h2, R.Sys.Hom.lim_of _ hL])
  have k3 g (hg : g ∈ H) : (X.C0.tensor E').limρ T g y' = y' := (coeff X.C0 i).lim_injective (fun _ => inj _) (by
    rw [R.Sys.Hom.lim_ρ, hy, map_sub, h3 g hg, R.Sys.limρ_of _ hL]
    congr 2
    change (X.C0.ρ L g).rTensor E b = b
    rw [show X.C0.ρ L g = .id from LinearMap.ext (fix g hg), rTensor_id_apply])
  obtain ⟨a, (a1 : (X.d0.app L).rTensor E' a = x'), (a2 : (X.C0.tensor E').of T L a = y')⟩ := h x' y' k1 k2 k3
  exact ⟨i.lTensor _ a + b, ⟨by rw [map_add, rl, a1, hx, sub_add_cancel], by rw [map_add, ← coeff_of hL, a2, hy, sub_add_cancel]⟩,
    by rw [map_add, (lTensor_exact _ ex hπ).apply_apply_eq_zero, zero_add]⟩

theorem Desc.emb (h : Desc (X.tensor E') T H L) (e : Emb (X.tensor E) T L) : Emb (X.tensor E'') T L := fun b b1 b2 => by
  obtain ⟨a, k, rfl⟩ := h.lift hL hi ex hπ fix (x := 0) (y := 0) (map_zero _) (by rw [map_zero, map_zero]) (fun _ _ => map_zero _)
    (b := b) (b1.trans (map_zero _).symm) (b2.trans (map_zero _).symm)
  rw [e a k.1 k.2]; exact map_zero _

theorem Desc.extend (h : Desc (X.tensor E') T H L) (h' : Desc (X.tensor E'') T H L) : Desc (X.tensor E) T H L := fun x y h1 h2 h3 => by
  obtain ⟨b, b1, b2⟩ := h' (π.lTensor _ x) ((coeff X.C0 π).lim T y) ((rl _ _ _).trans ((congrArg _ h1).trans (map_zero _)))
    ((coeff_lim _ _ _ _).trans ((congrArg _ h2).trans (coeff_of hL _ _ _)))
    fun g hg => ((coeff X.C0 π).lim_ρ g y).symm.trans (congrArg _ (h3 g hg))
  exact (h.lift hL hi ex hπ fix h1 h2 h3 b1 b2).imp fun _ k => k.1
end

variable {p : ℕ} [Fact p.Prime] {D : R.Setting p} [D.Strict] {T : D.Tower} {lam : ℤ_[p]ˣ} {B L : D.Adm T.n} {X : Cplx A D.GK (D.Adm T.n)}

variable (X B) in
def pairs : Submodule A (X.C1.obj B × X.C0.lim T.dir) where
  carrier := {z | ∃ (L : D.Adm T.n) (o : T.Over B.L L.L) (a : _), X.d0.app L a = X.C1.res o.le' z.1 ∧ X.C0.of T.dir L a = z.2} ∪ {_z | ¬ T.Bot B.L}
  zero_mem' := (em _).imp_left fun h : T.Bot B.L => ⟨B, h.over, 0, by simp⟩
  add_mem' := by
    rintro x y (⟨L, o, a, a1, a2⟩ | h) (⟨L', o', b, b1, b2⟩ | h) <;> try exact .inr h
    refine .inl ⟨_, o.sup o', X.C0.res le_sup_left a + X.C0.res le_sup_right b, ?_, ?_⟩
    · simp [X.d0.app_res, a1, b1, X.C1.res_res]
    · simp [X.C0.of_res o.mem_dir (o.sup o').mem_dir, X.C0.of_res o'.mem_dir (o.sup o').mem_dir, a2, b2]
  smul_mem' c _ := Or.imp_left fun ⟨L, o, a, a1, a2⟩ => ⟨L, o, c • a, by simp [a1, a2]⟩

theorem map_pairs {E E' : Type} [AddCommGroup E] [Module A E] [AddCommGroup E'] [Module A E'] (f : E →ₗ[A] E') {x y}
    (h : (x, y) ∈ pairs B (X.tensor E)) : (f.lTensor _ x, (coeff X.C0 f).lim T.dir y) ∈ pairs B (X.tensor E') :=
  Or.imp_left (fun ⟨L, o, a, a1, a2⟩ => ⟨L, o, f.lTensor _ a, (rl _ _ _).trans ((congrArg _ a1).trans (rl _ _ _).symm),
    (coeff_of o.mem_dir _ _ _).symm.trans (congrArg _ a2)⟩) h

section
variable (hX : X.ModP (D.frame T.n lam) p)
include hX

theorem Emb.over (e : Emb X T.dir B) (o : T.Over B.L L.L) : Emb X T.dir L := fun a a1 a2 => by
  refine R.Main.unipotent o.le (X.C0.ρ L) (hX.tors0 L) (hX.fix0 L) (ker (X.d0.app L) ⊓ ker (X.C0.of T.dir L)) ⊥ ?_ (by simp) ?_ ⟨a1, a2⟩
  · rintro g w ⟨h1 : _ = _, h2 : _ = _⟩
    simp [X.d0.app_ρ, h1, ← X.C0.limρ_of o.mem_dir, h2]
  · rintro w ⟨h1 : _ = _, h2 : _ = _⟩ h
    obtain ⟨w, rfl⟩ := hX.desc0.inv o.le' o.hasBottom w fun g hg => sub_eq_zero.1 (h g hg)
    rw [e w (hX.desc1.inj o.le' o.hasBottom (by rw [← X.d0.app_res, h1, map_zero]))
      ((X.C0.of_res o.bot.over.mem_dir o.mem_dir _ _).symm.trans h2)]
    exact map_zero _

theorem Emb.desc (e : Emb X T.dir B) (hB : T.Bot B.L) (h1 : ∀ x, X.d1.app B x = 0 → ∃ y, (x, y) ∈ pairs B X)
    (h0 : ∀ v, (0, X.d0.kerι.lim T.dir v) ∈ pairs B X) : Desc X T.dir B.L.sub B := fun x y hx hy inv => by
  obtain ⟨y', k⟩ := h1 x hx
  obtain ⟨v, hv⟩ := (X.d0.kerι_exact (y - y')).1 (by
    obtain ⟨L, o, a, a1, rfl : _ = y'⟩ := k.resolve_right (· hB)
    rw [map_sub, hy, X.d0.lim_of o.mem_dir, a1, X.C1.of_res hB.over.mem_dir o.mem_dir, sub_self])
  have : (x, y) ∈ pairs B X := by simpa [hv] using add_mem k (h0 v)
  obtain ⟨L, o, a, a1, rfl : _ = y⟩ := this.resolve_right (· hB)
  obtain ⟨a, rfl⟩ := hX.desc0.inv o.le' o.hasBottom a fun g hg => (e.over hX o).eq
    (by rw [X.d0.app_ρ, a1, ← X.C1.res_ρ, hX.fix1 B g hg]) (by rw [← X.C0.limρ_of o.mem_dir, inv g hg])
  exact ⟨a, hX.desc1.inj o.le' o.hasBottom ((X.d0.app_res _ _).symm.trans a1), (X.C0.of_res hB.over.mem_dir o.mem_dir _ _).symm⟩

theorem Desc.over (h : Desc X T.dir B.L.sub B) (e : Emb X T.dir B) (o : T.Over B.L L.L) : Desc X T.dir L.L.sub L := by
  have hL := o.mem_dir
  have hB := o.bot.over.mem_dir
  let ρ := (X.C1.ρ L).prod (X.C0.limρ T.dir)
  let δ := (X.d0.app L).prod (X.C0.of T.dir L)
  have inj : Injective δ := fun a b k => (e.over hX o).eq congr(($k).1) congr(($k).2)
  have eq g a : δ (X.C0.ρ L g a) = ρ g (δ a) := Prod.ext (X.d0.app_ρ _ _) (X.C0.limρ_of hL _ _).symm
  let P : Submodule A (X.C1.obj L × X.C0.lim T.dir) :=
    { carrier := {z | X.d1.app L z.1 = 0 ∧ X.d0.lim T.dir z.2 = X.C1.of T.dir L z.1 ∧ ∀ g ∈ L.L.sub, X.C0.limρ T.dir g z.2 = z.2}
      zero_mem' := by simp
      add_mem' a b := ⟨by simp [a.1, b.1], by simp [a.2.1, b.2.1], fun g hg => by simp [a.2.2 g hg, b.2.2 g hg]⟩
      smul_mem' c _ a := ⟨by simp [a.1], by simp [a.2.1], fun g hg => by simp [a.2.2 g hg]⟩ }
  have δP a : δ a ∈ P := ⟨X.dd a, X.d0.lim_of hL a, fun g hg => (X.C0.limρ_of hL _ _).trans (congrArg _ (hX.fix0 L g hg a))⟩
  have st g : P ≤ P.comap (ρ g) := fun z hz => ⟨by simp [ρ, X.d1.app_ρ, hz.1], by simp [ρ, X.d0.lim_ρ, hz.2.1, X.C1.limρ_of hL],
    fun k hk => by simpa [ρ] using congrArg (X.C0.limρ T.dir g) (hz.2.2 _ (Subgroup.Normal.conj_mem' (H := L.L.sub) inferInstance k hk g))⟩
  have fx g (hg : g ∈ L.L.sub) (z : P) : ρ g z = z := Prod.ext (hX.fix1 L g hg _) (z.2.2.2 g hg)
  have key := R.Main.unipotent o.le (ρ.subrepresentation P st) (fun z => Subtype.ext (Prod.ext (hX.tors1 L _)
    (show p • z.1.2 = 0 from R.Sys.lim_induction z.1.2 fun L _ x => by rw [← map_nsmul, hX.tors0, map_zero]))) (fun g hg z => Subtype.ext (fx g hg z))
    ⊤ ((range δ).comap P.subtype) (by simp) (fun g w ⟨a, ha⟩ => ⟨_, (eq g a).trans (congrArg _ ha)⟩) fun w _ hw => ?_
  · intro x y h1 h2 h3
    exact Exists.imp (fun _ => Prod.ext_iff.1) (key (x := ⟨(x, y), h1, h2, h3⟩) trivial)
  let c g := invFun δ (ρ g w - w)
  have hc g (hg : g ∈ B.L.sub) : δ (c g) = ρ g w - w := invFun_eq (hw g hg)
  obtain ⟨a, ha⟩ := hX.desc0.h1 (B := B) o.hasBottom c (fun g hg => by
    simpa only [c, fx g hg, sub_self, map_zero] using leftInverse_invFun inj 0) fun g hg k hk => inj (by
      rw [map_add, eq, hc _ (mul_mem hg hk), hc g hg, hc k hk, map_mul, map_sub, Module.End.mul_apply]; abel)
  have inv g (hg : g ∈ B.L.sub) : ρ g (w - δ a) = w - δ a := by
    rw [map_sub, sub_eq_sub_iff_sub_eq_sub, ← hc g hg, ha g hg, map_sub, eq]
  have m := sub_mem w.2 (δP a)
  obtain ⟨x, hx⟩ := hX.desc1.inv o.le' o.hasBottom (w - δ a).1 fun g hg => congr($(inv g hg).1)
  obtain ⟨b, b1, b2⟩ := h x (w - δ a).2 (hX.desc2.inj o.le' o.hasBottom (by rw [← X.d1.app_res, hx, m.1, map_zero]))
    (by rw [m.2.1, ← hx, X.C1.of_res hB hL]) fun g hg => congr($(inv g hg).2)
  exact ⟨X.C0.res o.le' b + a, (map_add _ _ _).trans (eq_sub_iff_add_eq.1
    (Prod.ext ((X.d0.app_res _ _).trans (b1 ▸ hx)) ((X.C0.of_res hB hL _ _).trans b2)))⟩
end

theorem exists_desc {𝔫 : Ideal A} (Z : Pair (D.frame T.n lam) 𝔫) (hp : (p : A) ∈ 𝔫)
    (hk : ∀ a : A ⧸ 𝔫, ¬ IsUnit a → IsNilpotent a) {V : MatRep D.GK (ZMod p) A} (rep : Z.X.Represents T.dir 𝔫 V)
    (hL : L ∈ T.dir.set) : ∃ L' ∈ T.dir.set, L ≤ L' ∧
      ∀ (E : Type) [AddCommGroup E] [Module A E], R.Lift.Nil 𝔫 E → Desc (Z.X.tensor E) T.dir L'.L.sub L' := by
  classical
  have f0 := Z.goodX.g0.flat; have f1 := Z.goodX.g1.flat; have f2 := Z.goodX.g2.flat
  obtain ⟨e, B₀, h₀, full⟩ := (Z.iota hp).exists_full hk
  obtain ⟨L₁, hL₁, gen⟩ := (Z.X.tensor (A ⧸ 𝔫)).d0.ker.exists_of_finset (T := T.dir)
    (Finset.univ.image fun i => rep.iso (R.Lift.nil_one 𝔫) (Pi.single i 1))
  obtain ⟨L₂, hL₂, l, l₁⟩ := T.dir.directed hL hL₁
  obtain ⟨B, L', ext, o, l₂⟩ := h₀.exists_ge hL₂
  have hB := o.bot
  have mB := hB.over.mem_dir
  have one (z : (Z.X.tensor (A ⧸ 𝔫)).d1.ker.obj B) : ∃ y, (z.1, y) ∈ pairs B (Z.X.tensor (A ⧸ 𝔫)) := by
    obtain ⟨h, r⟩ := (full _ ext.le hB).onto _ ((frame_isH1_iff_mem_chars B).1 (Z.truthX.t1.condition_apply_j (B := B) hB.bottom.hasBottom z))
    obtain ⟨z', r, e⟩ := (Z.iota_rel hp).1 r
    obtain ⟨y, hy⟩ := (Z.truthX.t1.null_iff (B := B) hB.bottom.hasBottom (z - z')).2 fun g hg => by
      rw [map_sub]; exact sub_eq_zero.2 (((Layer.mem_sub_inf_basisVectorStabilizer _).1 hg).elim (e g)).symm
    obtain ⟨N, o, a, ha, -⟩ := r.exists_at
    have := (pairs B (Z.X.tensor (A ⧸ 𝔫))).add_mem (x := (z.1 - z'.1, _)) (y := (z'.1, _))
      (.inl ⟨B, hB.over, y, hy.trans (R.Sys.res_refl _ _).symm, rfl⟩) (.inl ⟨N, o, a, ha, rfl⟩)
    rw [Prod.mk_add_mk, sub_add_cancel] at this
    exact ⟨_, this⟩
  have bot (E : Type) [AddCommGroup E] [Module A E] (hE : Module.IsTorsionBySet A E 𝔫) (e : Emb (Z.X.tensor E) T.dir B) :
      Desc (Z.X.tensor E) T.dir B.L.sub B := by
    refine e.desc (lam := lam) (Z.goodX.tensor_modP_of_isTorsionBySet hp hE) hB (fun x hx => ?_) fun v => ?_
    · obtain ⟨z, hz, rfl⟩ := (Z.goodX.span (B := B) hB.bottom.hasBottom E hE).trans (c := (pairs B (Z.X.tensor E)).map (fst _ _ _))
        (iSup_le fun φ => by rintro _ ⟨x, hx, rfl⟩; exact (one ⟨x, hx⟩).elim fun y h => ⟨_, map_pairs φ h, rfl⟩) hx
      exact ⟨z.2, hz⟩
    · have k : R.Lift.Kills 𝔫 E := fun a ha x => @hE x ⟨a, ha⟩
      have n : R.Lift.Nil 𝔫 E := ⟨1, by rwa [pow_one]⟩
      obtain ⟨v, rfl⟩ := (rep.iso n).surjective v
      change v ∈ (pairs B (Z.X.tensor E)).comap (inr _ _ _ ∘ₗ (Z.X.tensor E).d0.kerι.lim T.dir ∘ₗ (rep.iso n).toLinearMap)
      rw [← Finset.univ_sum_single v]
      refine Submodule.sum_mem _ fun i _ => ?_
      obtain ⟨x, hx⟩ := gen _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      have : Pi.single i (v i) = k.point (v i) ∘ Pi.single i 1 := funext fun j => by
        by_cases h : j = i <;> simp [h, show k.point (v i) 1 = v i from one_smul A _]
      let z := (Z.X.coefficientMapH0 (k.point (v i))).app L' (R.Sys.res _ (l₁.trans l₂) x)
      refine .inl ⟨L', o, z.1, z.2.trans (map_zero _).symm, ((Z.X.tensor E).d0.kerι_of o.mem_dir z).symm.trans
        (congrArg ((Z.X.tensor E).d0.kerι.lim T.dir) (?_ : _ = rep.iso n _))⟩
      rw [this, ← rep.nat (R.Lift.nil_one 𝔫), ← hx, ← R.Sys.of_res _ hL₁ o.mem_dir (l₁.trans l₂)]
      exact (Z.X.coefficientMapLimitH0_of _ o.mem_dir _).symm
  have top (E : Type) [AddCommGroup E] [Module A E] (hE : Module.IsTorsionBySet A E 𝔫) : Desc (Z.X.tensor E) T.dir L'.L.sub L' := by
    have k : R.Lift.Kills 𝔫 E := fun a ha x => @hE x ⟨a, ha⟩
    have e₀ : Emb (Z.X.tensor (A ⧸ 𝔫)) T.dir B := fun a a1 a2 => congrArg Subtype.val <|
      (LinearMap.map_eq_zero_iff _ ((Z.restriction_injective_h0_residue_tensor hp).of_injective mB) (x := ⟨a, a1⟩)).1 <|
      (LinearMap.map_eq_zero_iff _ (R.Sys.Hom.kerι_injective _)).1 ((R.Sys.Hom.kerι_of _ mB _).trans a2)
    let π : (E →₀ A ⧸ 𝔫) →ₗ[A] E := Finsupp.lsum ℕ k.point
    have e₁ := e₀.finsupp mB E
    have e := (bot (ker π) (fun x a => Subtype.ext (Finsupp.ext fun i => @torsion_quot _ _ 𝔫 _ a))
      (e₁.sub mB (ker π).injective_subtype)).emb mB (ker π).injective_subtype π.exact_subtype_ker_map
      (fun x => ⟨.single x 1, (Finsupp.lsum_single ..).trans (one_smul A x)⟩) (Z.goodX.g0.fix B) e₁
    exact (bot E hE e).over (lam := lam) (Z.goodX.tensor_modP_of_isTorsionBySet hp hE) e o
  refine ⟨L', o.mem_dir, l.trans l₂, ?_⟩
  rintro E _ _ ⟨k, hE⟩
  induction k generalizing E with
  | zero => exact top E fun x a => hE a (by simp) x
  | succ k ih =>
    let N := Submodule.torsionBySet A E 𝔫
    exact (top N (Submodule.torsionBySet_isTorsionBySet _)).extend o.mem_dir N.injective_subtype (exact_subtype_mkQ N) N.mkQ_surjective
      (Z.goodX.g0.fix L') (ih (E ⧸ N) fun a ha => N.mkQ_surjective.forall.2 fun x =>
      (Submodule.Quotient.mk_eq_zero N).2 ((Submodule.mem_torsionBySet_iff _ _).2 fun b => by
        rw [smul_smul, mul_comm]; exact hE _ (Ideal.mul_mem_mul ha b.2) x))

end ArtinSoluble.L.Rep.SelmerComparison
