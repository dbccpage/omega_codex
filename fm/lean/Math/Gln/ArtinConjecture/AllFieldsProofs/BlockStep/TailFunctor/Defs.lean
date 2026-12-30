import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.TailFunctor.FlatColon

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace ArtinAllFieldsProofs.AdicTailFunctor

open ArtinAllFields.EF.BlockStep₂ MvPowerSeries

open CategoryTheory

variable {𝔒 : Type} [CommRing 𝔒]

section Quot
variable {M M' : Type} [AddCommGroup M] [Module (DiscRing₂ 𝔒) M] [AddCommGroup M'] [Module (DiscRing₂ 𝔒) M']

def qA (p : Submodule (DiscRing₂ 𝔒) M) (p' : Submodule (DiscRing₂ 𝔒) M') (g : M →+ M') (h : ∀ m ∈ p, g m ∈ p') :
    M ⧸ p →+ M' ⧸ p' where
  toFun := Quotient.lift (fun m => (Submodule.Quotient.mk (g m) : M' ⧸ p')) (fun x y hxy => by
    rw [Submodule.Quotient.eq]
    have := (Submodule.quotientRel_def p).1 hxy
    simpa [map_sub] using h _ this)
  map_zero' := by
    rw [← Submodule.Quotient.mk_zero]
    show (Submodule.Quotient.mk (g 0) : M' ⧸ p') = 0
    simp
  map_add' x y := by
    induction x using Submodule.Quotient.induction_on with
    | _ x =>
    induction y using Submodule.Quotient.induction_on with
    | _ y =>
    rw [← Submodule.Quotient.mk_add]
    show (Submodule.Quotient.mk (g (x + y)) : M' ⧸ p') = Submodule.Quotient.mk (g x) + Submodule.Quotient.mk (g y)
    simp

@[simp] theorem quotientAddHom_mk (p : Submodule (DiscRing₂ 𝔒) M) (p' : Submodule (DiscRing₂ 𝔒) M') (g : M →+ M')
    (h : ∀ m ∈ p, g m ∈ p') (m : M) :
    qA p p' g h (Submodule.Quotient.mk m) = Submodule.Quotient.mk (g m) := rfl

theorem mem_smul_of_mem {K : Ideal (DiscRing₂ 𝔒)} {r : DiscRing₂ 𝔒} (hr : r ∈ K) (m : M) :
    r • m ∈ K • (⊤ : Submodule (DiscRing₂ 𝔒) M) := Submodule.smul_mem_smul hr Submodule.mem_top

theorem smul_mem_of_mul_mem (r : DiscRing₂ 𝔒) {K K' : Ideal (DiscRing₂ 𝔒)} (h : ∀ x ∈ K, r * x ∈ K') {m : M}
    (hm : m ∈ K • (⊤ : Submodule (DiscRing₂ 𝔒) M)) : r • m ∈ K' • (⊤ : Submodule (DiscRing₂ 𝔒) M) :=
  Submodule.smul_induction_on (p := fun m => r • m ∈ K' • (⊤ : Submodule (DiscRing₂ 𝔒) M)) hm
    (fun x hx n _ => by rw [smul_smul]; exact mem_smul_of_mem (h x hx) n)
    (fun x y hx hy => by rw [smul_add]; exact add_mem hx hy)

theorem map_mem_smul (g : M →ₗ[DiscRing₂ 𝔒] M') {K : Ideal (DiscRing₂ 𝔒)} {m : M}
    (hm : m ∈ K • (⊤ : Submodule (DiscRing₂ 𝔒) M)) : g m ∈ K • (⊤ : Submodule (DiscRing₂ 𝔒) M') :=
  Submodule.smul_induction_on (p := fun m => g m ∈ K • (⊤ : Submodule (DiscRing₂ 𝔒) M')) hm
    (fun x hx n _ => by rw [map_smul]; exact mem_smul_of_mem hx (g n))
    (fun x y hx hy => by rw [map_add]; exact add_mem hx hy)

theorem mem_smul_of_le {K K' : Ideal (DiscRing₂ 𝔒)} (hK : K ≤ K') {m : M}
    (hm : m ∈ K • (⊤ : Submodule (DiscRing₂ 𝔒) M)) : m ∈ K' • (⊤ : Submodule (DiscRing₂ 𝔒) M) :=
  Submodule.smul_mono_left hK hm

theorem mem_J_smul_iff {a b : ℕ} {m : M} :
    m ∈ J 𝔒 a b • (⊤ : Submodule (DiscRing₂ 𝔒) M) ↔ ∃ p q : M, DiscRing₂.s 𝔒 ^ a • p + DiscRing₂.γ 𝔒 ^ b • q = m := by
  rw [J_eq_sup, Submodule.sup_smul, Submodule.mem_sup, Submodule.ideal_span_singleton_smul,
    Submodule.ideal_span_singleton_smul]
  simp only [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and]
  constructor
  · rintro ⟨y, ⟨p, rfl⟩, z, ⟨q, rfl⟩, rfl⟩
    exact ⟨p, q, rfl⟩
  · rintro ⟨p, q, rfl⟩
    exact ⟨_, ⟨p, rfl⟩, _, ⟨q, rfl⟩, rfl⟩

theorem mem_J_zero (a : ℕ) (m : M) : m ∈ J 𝔒 a 0 • (⊤ : Submodule (DiscRing₂ 𝔒) M) := by
  rw [J_zero, Submodule.top_smul]; exact Submodule.mem_top

end Quot

section Lim
variable (𝔒)

abbrev Q (a b : ℕ) (N : Type) [AddCommGroup N] [Module (DiscRing₂ 𝔒) N] : Type :=
  N ⧸ (J 𝔒 a b • (⊤ : Submodule (DiscRing₂ 𝔒) N))

variable (N : Type) [AddCommGroup N] [Module (DiscRing₂ 𝔒) N]

def πQ (a b : ℕ) : Q 𝔒 a (b + 1) N →ₗ[DiscRing₂ 𝔒] Q 𝔒 a b N :=
  Submodule.mapQ _ _ LinearMap.id (fun _ hm => mem_smul_of_le (J_mono le_rfl (Nat.le_succ b)) hm)

@[simp] theorem πQ_mk (a b : ℕ) (m : N) :
    πQ 𝔒 N a b (Submodule.Quotient.mk m) = Submodule.Quotient.mk m := rfl

def C (a : ℕ) : Submodule (DiscRing₂ 𝔒) (∀ b, Q 𝔒 a b N) where
  carrier := {x | ∀ b, πQ 𝔒 N a b (x (b + 1)) = x b}
  add_mem' {x y} hx hy b := by simp [hx b, hy b]
  zero_mem' b := by simp
  smul_mem' r x hx b := by simp [hx b]

variable {𝔒 N}

theorem level_compat_succ {a : ℕ} (x : C 𝔒 N a) (b : ℕ) : πQ 𝔒 N a b (x.1 (b + 1)) = x.1 b := x.2 b

theorem Q_zero {a : ℕ} (q : Q 𝔒 a 0 N) : q = 0 := by
  induction q using Submodule.Quotient.induction_on with
  | _ m => exact (Submodule.Quotient.mk_eq_zero _).2 (mem_J_zero a m)

theorem C_mk_of_le {a : ℕ} (x : C 𝔒 N a) {b b' : ℕ} (hb : b ≤ b') {m : N}
    (hm : x.1 b' = Submodule.Quotient.mk m) : x.1 b = Submodule.Quotient.mk m := by
  induction b', hb using Nat.le_induction with
  | base => exact hm
  | succ n hn ih =>
    apply ih
    rw [← level_compat_succ x n, hm, πQ_mk]

end Lim

section Maps
variable {N N' : Type} [AddCommGroup N] [Module (DiscRing₂ 𝔒) N] [AddCommGroup N'] [Module (DiscRing₂ 𝔒) N']

def levelAddHom₂ (a a' : ℕ) (g : N →+ N')
    (h : ∀ b, ∀ m ∈ J 𝔒 a b • (⊤ : Submodule (DiscRing₂ 𝔒) N), g m ∈ J 𝔒 a' b • (⊤ : Submodule (DiscRing₂ 𝔒) N')) :
    C 𝔒 N a →+ C 𝔒 N' a' where
  toFun x := ⟨fun b => qA _ _ g (h b) (x.1 b), fun b => by
    show πQ 𝔒 N' a' b (qA _ _ g (h (b + 1)) (x.1 (b + 1))) = qA _ _ g (h b) (x.1 b)
    rw [← level_compat_succ x b]
    generalize x.1 (b + 1) = q
    induction q using Submodule.Quotient.induction_on with
    | _ m => rfl⟩
  map_zero' := Subtype.ext <| funext fun b => map_zero (qA _ _ g (h b))
  map_add' x y := Subtype.ext <| funext fun b => map_add (qA _ _ g (h b)) (x.1 b) (y.1 b)

theorem levelAddHom_apply (a a' : ℕ) (g : N →+ N') (h) (x : C 𝔒 N a) (b : ℕ) :
    (levelAddHom₂ a a' g h x).1 b = qA _ _ g (h b) (x.1 b) := rfl

def levelAddHomSucc (a a' : ℕ) (g : N →+ N')
    (h : ∀ b, ∀ m ∈ J 𝔒 a (b + 1) • (⊤ : Submodule (DiscRing₂ 𝔒) N),
      g m ∈ J 𝔒 a' b • (⊤ : Submodule (DiscRing₂ 𝔒) N')) :
    C 𝔒 N a →+ C 𝔒 N' a' where
  toFun x := ⟨fun b => qA _ _ g (h b) (x.1 (b + 1)), fun b => by
    show πQ 𝔒 N' a' b (qA _ _ g (h (b + 1)) (x.1 (b + 1 + 1))) = qA _ _ g (h b) (x.1 (b + 1))
    rw [← level_compat_succ x (b + 1)]
    generalize x.1 (b + 1 + 1) = q
    induction q using Submodule.Quotient.induction_on with
    | _ m => rfl⟩
  map_zero' := Subtype.ext <| funext fun b => map_zero (qA _ _ g (h b))
  map_add' x y := Subtype.ext <| funext fun b => map_add (qA _ _ g (h b)) (x.1 (b + 1)) (y.1 (b + 1))

theorem levelAddHomSucc_apply (a a' : ℕ) (g : N →+ N') (h) (x : C 𝔒 N a) (b : ℕ) :
    (levelAddHomSucc a a' g h x).1 b = qA _ _ g (h b) (x.1 (b + 1)) := rfl

def lev (a a' : ℕ) (g : N →ₗ[DiscRing₂ 𝔒] N')
    (h : ∀ b, ∀ m ∈ J 𝔒 a b • (⊤ : Submodule (DiscRing₂ 𝔒) N), g m ∈ J 𝔒 a' b • (⊤ : Submodule (DiscRing₂ 𝔒) N')) :
    C 𝔒 N a →ₗ[DiscRing₂ 𝔒] C 𝔒 N' a' where
  toFun := levelAddHom₂ a a' g.toAddMonoidHom h
  map_add' := map_add _
  map_smul' r x := Subtype.ext <| funext fun b => by
    show qA _ _ g.toAddMonoidHom (h b) (r • x.1 b) = r • qA _ _ g.toAddMonoidHom (h b) (x.1 b)
    generalize x.1 b = q
    induction q using Submodule.Quotient.induction_on with
    | _ m =>
      show (Submodule.Quotient.mk (g (r • m)) : Q 𝔒 a' b N') = r • Submodule.Quotient.mk (g m)
      rw [g.map_smul, Submodule.Quotient.mk_smul]

theorem lev_apply (a a' : ℕ) (g : N →ₗ[DiscRing₂ 𝔒] N') (h) (x : C 𝔒 N a) (b : ℕ) :
    (lev a a' g h x).1 b = qA _ _ g.toAddMonoidHom (h b) (x.1 b) := rfl

theorem lev_mk (a a' : ℕ) (g : N →ₗ[DiscRing₂ 𝔒] N') (h) (x : C 𝔒 N a) (b : ℕ) {m : N}
    (hm : x.1 b = Submodule.Quotient.mk m) : (lev a a' g h x).1 b = Submodule.Quotient.mk (g m) := by
  rw [lev_apply, hm]; rfl

end Maps

section Dir
variable (𝔒) (N : Type) [AddCommGroup N] [Module (DiscRing₂ 𝔒) N]

def τ (i j : ℕ) (hij : i ≤ j) : C 𝔒 N i →ₗ[DiscRing₂ 𝔒] C 𝔒 N j :=
  lev i j (DiscRing₂.s 𝔒 ^ (j - i) • LinearMap.id) (fun b m hm => by
    have := smul_mem_of_mul_mem (DiscRing₂.s 𝔒 ^ (j - i)) (K := J 𝔒 i b) (K' := J 𝔒 j b) (fun x hx => by
      have := s_pow_mul_mem (k := j - i) hx
      rwa [Nat.add_sub_cancel' hij] at this) hm
    simpa using this)

variable {𝔒 N}

theorem τ_mk {i j : ℕ} (hij : i ≤ j) (x : C 𝔒 N i) (b : ℕ) {m : N}
    (hm : x.1 b = Submodule.Quotient.mk m) :
    (τ 𝔒 N i j hij x).1 b = Submodule.Quotient.mk (DiscRing₂.s 𝔒 ^ (j - i) • m) := by
  rw [τ, lev_mk _ _ _ _ x b hm]; rfl

instance dirSys : DirectedSystem (fun a => C 𝔒 N a) (fun i j h => ⇑(τ 𝔒 N i j h)) where
  map_self i x := Subtype.ext <| funext fun b => by
    obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ (x.1 b)
    rw [τ_mk _ x b hm.symm, ← hm, Nat.sub_self, pow_zero, one_smul]
  map_map k j i hij hjk x := Subtype.ext <| funext fun b => by
    obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ (x.1 b)
    rw [τ_mk _ _ b (τ_mk _ x b hm.symm), τ_mk _ x b hm.symm, smul_smul, ← pow_add,
      show k - j + (j - i) = k - i by omega]

variable (𝔒 N)

abbrev TailModule : Type := Module.DirectLimit (fun a => C 𝔒 N a) (τ 𝔒 N)

abbrev ofG (a : ℕ) : C 𝔒 N a →ₗ[DiscRing₂ 𝔒] TailModule 𝔒 N := Module.DirectLimit.of (DiscRing₂ 𝔒) ℕ _ (τ 𝔒 N) a

variable {𝔒 N}

theorem toDirectLimit_transition {i j : ℕ} (hij : i ≤ j) (x : C 𝔒 N i) : ofG 𝔒 N j (τ 𝔒 N i j hij x) = ofG 𝔒 N i x :=
  Module.DirectLimit.of_f

theorem exists_toDirectLimit_eq (z : TailModule 𝔒 N) : ∃ a x, ofG 𝔒 N a x = z := Module.DirectLimit.exists_of z

theorem exists_ge_toDirectLimit_eq (z : TailModule 𝔒 N) (a₀ : ℕ) : ∃ a, a₀ ≤ a ∧ ∃ x, ofG 𝔒 N a x = z := by
  obtain ⟨a, x, rfl⟩ := exists_toDirectLimit_eq z
  exact ⟨max a a₀, le_max_right _ _, τ 𝔒 N a _ (le_max_left _ _) x, toDirectLimit_transition _ _⟩

theorem exists_transition_eq_zero_of_toDirectLimit_eq_zero {a : ℕ} {x : C 𝔒 N a} (h : ofG 𝔒 N a x = 0) :
    ∃ j, ∃ hj : a ≤ j, τ 𝔒 N a j hj x = 0 :=
  Module.DirectLimit.of.zero_exact h

end Dir

section Fun
variable {N N' N'' : Type} [AddCommGroup N] [Module (DiscRing₂ 𝔒) N] [AddCommGroup N'] [Module (DiscRing₂ 𝔒) N']
  [AddCommGroup N''] [Module (DiscRing₂ 𝔒) N'']

def levelLinearMap (a : ℕ) (g : N →ₗ[DiscRing₂ 𝔒] N') : C 𝔒 N a →ₗ[DiscRing₂ 𝔒] C 𝔒 N' a :=
  lev a a g (fun _ _ hm => map_mem_smul g hm)

theorem levelLinearMap_mk (a : ℕ) (g : N →ₗ[DiscRing₂ 𝔒] N') (x : C 𝔒 N a) (b : ℕ) {m : N}
    (hm : x.1 b = Submodule.Quotient.mk m) : (levelLinearMap a g x).1 b = Submodule.Quotient.mk (g m) :=
  lev_mk _ _ _ _ x b hm

theorem levelLinearMap_transition {i j : ℕ} (hij : i ≤ j) (g : N →ₗ[DiscRing₂ 𝔒] N') (x : C 𝔒 N i) :
    levelLinearMap j g (τ 𝔒 N i j hij x) = τ 𝔒 N' i j hij (levelLinearMap i g x) := Subtype.ext <| funext fun b => by
  obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ (x.1 b)
  rw [levelLinearMap_mk _ _ _ b (τ_mk _ x b hm.symm), τ_mk _ _ b (levelLinearMap_mk _ _ x b hm.symm), map_smul]

def Gmap (g : N →ₗ[DiscRing₂ 𝔒] N') : TailModule 𝔒 N →ₗ[DiscRing₂ 𝔒] TailModule 𝔒 N' :=
  Module.DirectLimit.map (fun a => levelLinearMap a g)
    (fun i j h => LinearMap.ext fun x => levelLinearMap_transition h g x)

theorem tailMap_of (g : N →ₗ[DiscRing₂ 𝔒] N') (a : ℕ) (x : C 𝔒 N a) :
    Gmap g (ofG 𝔒 N a x) = ofG 𝔒 N' a (levelLinearMap a g x) :=
  Module.DirectLimit.map_apply_of (fun a => levelLinearMap a g) (fun i j h => LinearMap.ext fun x => levelLinearMap_transition h g x) x

theorem tailFunctor_linearMap_ext {g₁ g₂ : TailModule 𝔒 N →ₗ[DiscRing₂ 𝔒] TailModule 𝔒 N'}
    (h : ∀ a x, g₁ (ofG 𝔒 N a x) = g₂ (ofG 𝔒 N a x)) : g₁ = g₂ :=
  Module.DirectLimit.hom_ext fun a => LinearMap.ext fun x => h a x

theorem levelLinearMap_eq_of_forall_mk (a : ℕ) {g₁ g₂ : N →ₗ[DiscRing₂ 𝔒] N'} (x : C 𝔒 N a) {y : C 𝔒 N' a}
    (h : ∀ b m, x.1 b = Submodule.Quotient.mk m → y.1 b = Submodule.Quotient.mk (g₁ m))
    (h2 : g₁ = g₂) : levelLinearMap a g₂ x = y := by
  subst h2
  exact Subtype.ext <| funext fun b => by
    obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ (x.1 b)
    rw [levelLinearMap_mk _ _ x b hm.symm, h b m hm.symm]

theorem tailFunctorMap_id : Gmap (LinearMap.id : N →ₗ[DiscRing₂ 𝔒] N) = LinearMap.id :=
  tailFunctor_linearMap_ext fun a x => by
    rw [tailMap_of, LinearMap.id_apply]
    congr 1
    exact levelLinearMap_eq_of_forall_mk a x (fun b m hm => hm) rfl

theorem tailFunctorMap_comp (g : N →ₗ[DiscRing₂ 𝔒] N') (g' : N' →ₗ[DiscRing₂ 𝔒] N'') :
    Gmap (g' ∘ₗ g) = Gmap g' ∘ₗ Gmap g :=
  tailFunctor_linearMap_ext fun a x => by
    rw [LinearMap.comp_apply, tailMap_of, tailMap_of, tailMap_of]
    congr 1
    exact levelLinearMap_eq_of_forall_mk a x (fun b m hm => levelLinearMap_mk _ _ _ b (levelLinearMap_mk _ _ x b hm)) rfl

theorem tailFunctorMap_add (g₁ g₂ : N →ₗ[DiscRing₂ 𝔒] N') : Gmap (g₁ + g₂) = Gmap g₁ + Gmap g₂ :=
  tailFunctor_linearMap_ext fun a x => by
    rw [LinearMap.add_apply, tailMap_of, tailMap_of, tailMap_of, ← map_add]
    congr 1
    exact levelLinearMap_eq_of_forall_mk a x (fun b m hm => by
      show (levelLinearMap a g₁ x).1 b + (levelLinearMap a g₂ x).1 b = _
      rw [levelLinearMap_mk _ _ x b hm, levelLinearMap_mk _ _ x b hm, ← Submodule.Quotient.mk_add]; rfl) rfl

theorem tailFunctorMap_smul (r : DiscRing₂ 𝔒) (g : N →ₗ[DiscRing₂ 𝔒] N') : Gmap (r • g) = r • Gmap g :=
  tailFunctor_linearMap_ext fun a x => by
    rw [LinearMap.smul_apply, tailMap_of, tailMap_of, ← map_smul]
    congr 1
    exact levelLinearMap_eq_of_forall_mk a x (fun b m hm => by
      show r • (levelLinearMap a g x).1 b = _
      rw [levelLinearMap_mk _ _ x b hm, ← Submodule.Quotient.mk_smul]; rfl) rfl

variable (𝔒)

def TailFunctor : ModuleCat.{0} (DiscRing₂ 𝔒) ⥤ ModuleCat.{0} (DiscRing₂ 𝔒) where
  obj N := ModuleCat.of (DiscRing₂ 𝔒) (TailModule 𝔒 N)
  map f := ModuleCat.ofHom (Gmap f.hom)
  map_id N := ModuleCat.hom_ext (by simpa using tailFunctorMap_id)
  map_comp f g := ModuleCat.hom_ext (by simpa using tailFunctorMap_comp f.hom g.hom)

instance TailFunctor_additive : (TailFunctor 𝔒).Additive where
  map_add {_ _ f g} := ModuleCat.hom_ext (by
    show Gmap (f + g).hom = (ModuleCat.ofHom (Gmap f.hom) + ModuleCat.ofHom (Gmap g.hom)).hom
    rw [ModuleCat.hom_add, ModuleCat.hom_add, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom]
    exact tailFunctorMap_add f.hom g.hom)

instance TailFunctor_linear : (TailFunctor 𝔒).Linear (DiscRing₂ 𝔒) where
  map_smul f r := ModuleCat.hom_ext (by
    show Gmap (r • f).hom = (r • ModuleCat.ofHom (Gmap f.hom)).hom
    rw [ModuleCat.hom_smul, ModuleCat.hom_smul, ModuleCat.hom_ofHom]
    exact tailFunctorMap_smul r f.hom)

theorem tailFunctor_map_hom {N N' : ModuleCat.{0} (DiscRing₂ 𝔒)} (f : N ⟶ N') : ((TailFunctor 𝔒).map f).hom = Gmap f.hom := rfl

def classAtLevel (a : ℕ) (N : Type) [AddCommGroup N] [Module (DiscRing₂ 𝔒) N] : N →ₗ[DiscRing₂ 𝔒] C 𝔒 N a where
  toFun n := ⟨fun _ => Submodule.Quotient.mk n, fun _ => rfl⟩
  map_add' x y := Subtype.ext <| funext fun _ => Submodule.Quotient.mk_add _
  map_smul' r x := Subtype.ext <| funext fun _ => Submodule.Quotient.mk_smul _ _ _

theorem chat_apply_eq_quotient_mk (a : ℕ) (n : N) (b : ℕ) : (classAtLevel 𝔒 a N n).1 b = Submodule.Quotient.mk n := rfl

def ιG : 𝟭 (ModuleCat.{0} (DiscRing₂ 𝔒)) ⟶ TailFunctor 𝔒 where
  app N := ModuleCat.ofHom (ofG 𝔒 N 1 ∘ₗ classAtLevel 𝔒 1 N)
  naturality N N' f := ModuleCat.hom_ext <| LinearMap.ext fun n => by
    show ofG 𝔒 N' 1 (classAtLevel 𝔒 1 N' (f.hom n)) = Gmap f.hom (ofG 𝔒 N 1 (classAtLevel 𝔒 1 N n))
    rw [tailMap_of]
    rfl

theorem ιG_app (N : ModuleCat.{0} (DiscRing₂ 𝔒)) (n : N) : ((ιG 𝔒).app N).hom n = ofG 𝔒 N 1 (classAtLevel 𝔒 1 N n) := rfl

end Fun

theorem lift_seq {X Y : ℕ → Type} (πX : ∀ b, X (b + 1) → X b) (φ : ∀ b, X b → Y b) (y : ∀ b, Y b)
    (h0 : ∃ x, φ 0 x = y 0)
    (hstep : ∀ b (x : X b), φ b x = y b → ∃ x' : X (b + 1), πX b x' = x ∧ φ (b + 1) x' = y (b + 1)) :
    ∃ x : ∀ b, X b, (∀ b, πX b (x (b + 1)) = x b) ∧ ∀ b, φ b (x b) = y b := by
  classical
  let g : ∀ b, {x : X b // φ b x = y b} := fun b =>
    Nat.rec (motive := fun b => {x : X b // φ b x = y b}) ⟨h0.choose, h0.choose_spec⟩
      (fun b ih => ⟨(hstep b ih.1 ih.2).choose, (hstep b ih.1 ih.2).choose_spec.2⟩) b
  exact ⟨fun b => (g b).1, fun b => (hstep b (g b).1 (g b).2).choose_spec.1, fun b => (g b).2⟩

end ArtinAllFieldsProofs.AdicTailFunctor
