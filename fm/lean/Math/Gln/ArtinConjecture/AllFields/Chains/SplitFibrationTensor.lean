import Gln.ArtinConjecture.AllFields.Chains.SplitFibration
noncomputable section
open scoped Classical TensorProduct
open Function
namespace ArtinAllFields.Ch.Split
open Sys
open ArtinSoluble.Z.K hiding ExactAt cob
attribute [-simp] Subgroup.coe_subtype MonoidHom.ker_id
variable {R Γ Γ' L I I' J A A' B C C' M N : Type} [CommRing R] [Group Γ] [Group Γ'] [Group L] [AddCommGroup A] [Module R A]
  [AddCommGroup A'] [Module R A'] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] [AddCommGroup C'] [Module R C']
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {e : ℤ}

theorem isEquiv_of_section [DifferentialGrading A] [DifferentialGrading M] [DifferentialGrading N] {m : A →ₗ[R] M} {i : M →ₗ[R] A} {f : M →ₗ[R] N} (hm : IsHom 0 m) (hi : IsHom 0 i)
    (s : ∀ x, m (i x) = x) (h : IsEquiv R e (f ∘ₗ m)) : IsEquiv R e f := by
  obtain ⟨g, hg, a, b⟩ := h.inv
  refine ⟨by simpa [comp_def, s] using h.toIsHom.comp hi, m ∘ₗ g, (hm.comp hg).cast (add_zero _), ?_, b⟩
  exact ((a.left hm).right hi).congr (by simp [s])

theorem isEquiv_of_bijective [DifferentialGrading A] [DifferentialGrading M] [DifferentialGrading N] {m : A →ₗ[R] M} {f : M →ₗ[R] N} (hA : IsDifferentialGraded R A) (hM : IsDifferentialGraded R M) (hm : IsHom 0 m)
    (b : Bijective m) (h : IsEquiv R e (f ∘ₗ m)) : IsEquiv R e f := by
  obtain ⟨i, s⟩ : ∃ i : M →ₗ[R] A, ∀ x, m (i x) = x := ⟨(LinearEquiv.ofBijective m b).symm, (LinearEquiv.ofBijective m b).apply_symm_apply⟩
  refine isEquiv_of_section hm ⟨fun n x hx => ?_, fun x => b.1 (by rw [← hm.comm, s, s])⟩ s h
  have : hA.part n (i x) = i x := b.1 (by rw [hm.deg.map_part hA hM, s, add_zero, hM.part_self hx])
  rw [← this, add_zero]; exact hA.part_mem _ _

structure IsTens (Ψ : Sys R L J B) (𝒮 : Submodule R B) (Φ : Sys R Γ I A) (q : Γ →* L) (π : I → J) (V : Submodule R A) (T : Sys R Γ I C)
    (μ : A →ₗ[R] B →ₗ[R] C) : Prop where
  ov : IsOver Φ Ψ.act q π V
  base : Ψ.Valid
  stable : ∀ γ, ∀ b ∈ 𝒮, Ψ.ρ γ b ∈ 𝒮
  valid : T.Valid
  act : T.act = Φ.act
  eqv : ∀ γ a b, T.ρ γ (μ a b) = μ (Φ.ρ γ a) (Ψ.ρ (q γ) b)
  mem : ∀ s, ∀ a ∈ V, ∀ b ∈ 𝒮, μ a b ∈ T.sub s
  null : ∀ s a, ∀ b ∈ Ψ.null (s.map π), μ a b ∈ T.null s
  gen : ∀ s, T.sub s ≤ Submodule.map₂ μ V 𝒮 ⊔ T.null s
  ker : ∀ s n (a : Fin n → V) (b : Fin n → 𝒮), ∑ i, μ (a i) (b i) ∈ T.null s → ∃ (κ : Type) (t : Finset κ) (e : κ → V) (r : κ → Fin n → R),
    (∀ i, a i = ∑ j ∈ t, r j i • e j) ∧ ∀ j ∈ t, ∑ i, r j i • (b i).1 ∈ Ψ.null (s.map π)

variable {Ψ : Sys R L J B} {𝒮 : Submodule R B} {Φ : Sys R Γ I A} {q : Γ →* L} {π : I → J} {V : Submodule R A} {T : Sys R Γ I C}
  {μ : A →ₗ[R] B →ₗ[R] C} {Φ' : Sys R Γ' I' A'} {q' : Γ' →* L} {π' : I' → J} {V' : Submodule R A'} {T' : Sys R Γ' I' C'} {μ' : A' →ₗ[R] B →ₗ[R] C'}

namespace IsTens
variable (h : IsTens Ψ 𝒮 Φ q π V T μ) (h' : IsTens Ψ 𝒮 Φ' q' π' V' T' μ')
include h

theorem mem' {s a} (m : a ∈ Φ.sub s) (b : 𝒮) : μ a b ∈ T.sub s := h.mem s a ((h.ov.sub s).le m) b b.2

theorem isMap (b : 𝒮) : (cov Φ q).IsMap T Subtype.val id (μ · b) :=
  ⟨fun _ _ => by rw [h.act]; rfl, fun _ _ => ⟨by simp, by simp⟩, fun γ _ _ a _ => by rw [h.eqv, γ.2, h.base.ρ_one]; rfl,
    fun s _ a m => by simpa using h.mem' m b, fun s _ a _ m => by simp [show a = 0 from (h.ov.null s).le m]⟩

def pair : 𝒮 →ₗ[R] (cov Φ q).Ch →ₗ[R] T.Ch where
  toFun b := Sys.map _ _ id (μ · b)
  map_add' b c := hom_ext fun s _ a m => by
    simp only [LinearMap.add_apply, (h.isMap _).map_of m]
    simpa using ((isCo_of T).lin s).add _ (h.mem' m b) _ (h.mem' m c)
  map_smul' r b := hom_ext fun s _ a m => by
    simp only [LinearMap.smul_apply, (h.isMap _).map_of m]
    simpa using ((isCo_of T).lin s).smul r _ (h.mem' m b)

theorem pair_of (b : 𝒮) {s a} (m : a ∈ Φ.sub s) : h.pair b ((cov Φ q).of s a) = T.of s (μ a b) := ((h.isMap b).map_of m).trans (by simp)

theorem isHom (b : 𝒮) : IsHom 0 (h.pair b) := (h.isMap b).isHom h.ov.vc h.valid

theorem pair_τ (γ : L) (b : 𝒮) (x) : h.pair ⟨_, h.stable γ b b.2⟩ (h.ov.τ γ x) = h.pair b x := by
  obtain ⟨γ, rfl⟩ := h.ov.sq γ
  induction x using Ch.ind with
  | of s a m => rw [(h.ov.τ_spec γ).2, h.pair_of b m, h.pair_of _ (h.ov.valid.sub_act γ s a m), ← h.eqv, ← h.act, h.valid.of_act γ (h.mem' m b)]
  | add x y a b => simp only [map_add, a, b]

theorem pair_null {t} (b : 𝒮) (n : b.1 ∈ Ψ.null t) : ∀ x ∈ car Φ q π t, h.pair b x = 0 := map_mem_submodule_of_mem_car (P := ⊥) _ fun s l a m => by
  rw [h.pair_of b m]
  exact of_eq_zero ((em _).imp_right fun ne => .inr (h.null s a _ (h.base.null_anti (by simpa) l n)))

theorem exists_tens {s x} (m : x ∈ T.sub s) : ∃ z : V ⊗[R] 𝒮, x - TensorProduct.lift (μ.domRestrict₁₂ V 𝒮) z ∈ T.null s := by
  obtain ⟨y, hy, n, hn, rfl⟩ := Submodule.mem_sup.1 (h.gen s m)
  obtain ⟨z, rfl⟩ := Submodule.map₂_le (r := LinearMap.range (TensorProduct.lift (μ.domRestrict₁₂ V 𝒮))).2
    (fun a ha b hb => ⟨⟨a, ha⟩ ⊗ₜ ⟨b, hb⟩, rfl⟩) hy
  exact ⟨z, by simpa⟩

theorem exists_sum {s x} (m : x ∈ T.sub s) : ∃ (n : ℕ) (a : Fin n → V) (b : Fin n → 𝒮), T.of s x = ∑ i, h.pair (b i) ((cov Φ q).of s (a i)) := by
  obtain ⟨z, hz⟩ := h.exists_tens m
  obtain ⟨n, a, b, rfl⟩ := z.exists_sum_tmul_eq
  have : ((isCo_of T).lin s).lm (⟨x, m⟩ - ∑ i, ⟨_, h.mem' (h.ov.mem s (a i)) (b i)⟩) = 0 :=
    of_null (by simpa [LinearMap.domRestrict₁₂_apply] using hz)
  rw [map_sub, map_sum, sub_eq_zero] at this
  exact ⟨n, a, b, this.trans (Finset.sum_congr rfl fun i _ => (h.pair_of _ (h.ov.mem s _)).symm)⟩

theorem ind {P : T.Ch → Prop} (of : ∀ b x, P (h.pair b x)) (add : ∀ x y, P x → P y → P (x + y)) : ∀ x, P x :=
  Ch.ind (fun s x m => by
    obtain ⟨n, a, b, e⟩ := h.exists_sum m
    rw [e]; exact Finset.sum_induction _ P add (by simpa using of 0 0) fun _ _ => of _ _) add

theorem exists_desc (p : 𝒮 →ₗ[R] (cov Φ q).Ch →ₗ[R] M) (inv : ∀ γ (b : 𝒮) x, p ⟨_, h.stable γ b b.2⟩ (h.ov.τ γ x) = p b x)
    (null : ∀ t (b : 𝒮), b.1 ∈ Ψ.null t → ∀ x ∈ car Φ q π t, p b x = 0) : ∃ F : T.Ch →ₗ[R] M, ∀ b x, F (h.pair b x) = p b x := by
  obtain ⟨o, ho⟩ : ∃ o : List I → V →ₗ[R] (cov Φ q).Ch, ∀ s a, o s a = (cov Φ q).of s a :=
    ⟨fun s => ((isCo_of (cov Φ q)).lin s).lm ∘ₗ Submodule.inclusion (h.ov.sub s).ge, fun _ _ => rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : List I → V ⊗[R] 𝒮 →ₗ[R] M, ∀ s a b, β s (a ⊗ₜ b) = p b (o s a) :=
    ⟨fun s => TensorProduct.lift (p.flip ∘ₗ o s), fun _ _ _ => rfl⟩
  obtain ⟨ν, hν, ex⟩ : ∃ ν : V ⊗[R] 𝒮 →ₗ[R] C, (∀ a b, ν (a ⊗ₜ b) = μ a.1 b.1) ∧ ∀ {s x}, x ∈ T.sub s → ∃ z, x - ν z ∈ T.null s :=
    ⟨_, fun _ _ => by rfl, h.exists_tens⟩
  have zero {s z} (m : ν z ∈ T.null s) : β s z = 0 := by
    obtain ⟨n, a, b, rfl⟩ := z.exists_sum_tmul_eq
    obtain ⟨κ, t, e, r, ha, hb⟩ := h.ker s n a b (by simpa only [map_sum, hν] using m)
    simp only [ha, TensorProduct.sum_tmul, TensorProduct.smul_tmul]
    rw [Finset.sum_comm, map_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [← TensorProduct.tmul_sum, hβ, ho]
    exact null _ _ (by simpa using hb j hj) _ (of_mem_car (.refl _) _)
  let η (s x) := β s (Classical.epsilon fun z => x - ν z ∈ T.null s)
  have key {s x} (z) (m : x - ν z ∈ T.null s) : η s x = β s z := by
    rw [← sub_eq_zero, ← map_sub]
    exact zero (by simpa using sub_mem m (Classical.epsilon_spec (p := fun z => x - ν z ∈ T.null s) ⟨z, m⟩))
  have co : T.IsCo η := by
    refine ⟨fun x => LinearMap.congr_fun (g := 0) (TensorProduct.ext' (by simp [hβ, ho])) _, fun s => ⟨fun x m y n => ?_, fun r x m => ?_⟩,
      fun s x _ m => by rw [key 0 (by simpa), map_zero], fun γ s x m _ => ?_⟩ <;> obtain ⟨z, hz⟩ := ex m
    · obtain ⟨w, hw⟩ := ex n
      rw [key z hz, key w hw, key (z + w) (by rw [map_add, add_sub_add_comm]; exact add_mem hz hw), map_add]
    · rw [key z hz, key (r • z) (by rw [map_smul, ← smul_sub]; exact Submodule.smul_mem _ r hz), map_smul]
    · obtain ⟨n, a, b, rfl⟩ := z.exists_sum_tmul_eq
      rw [key _ hz, key (∑ i, (⟨_, (h.ov.sub _).le (h.ov.valid.sub_act γ s _ (h.ov.mem s (a i)))⟩ : V) ⊗ₜ (⟨_, h.stable (q γ) _ (b i).2⟩ : 𝒮))]
      · simp only [map_sum, hβ, ho, h.act, ← (h.ov.τ_spec γ).2, inv]
      · have : (h.valid.lin γ).mk' _ _ ∈ _ := h.valid.null_act γ s _ hz
        simp only [map_sub, map_sum, hν] at this ⊢
        simpa only [IsLinearMap.mk'_apply, h.eqv] using this
  refine ⟨T.desc η, fun b => Ch.ind (fun s a m => ?_) fun x y a b => by simp only [map_add, a, b]⟩
  rw [h.pair_of b m, co.desc_of (h.mem' m b), key (⟨a, (h.ov.sub s).le m⟩ ⊗ₜ b) (by simp [hν]), hβ, ho]

def Lifts (f : (cov Φ q).Ch →ₗ[R] (cov Φ' q').Ch) (F : T.Ch →ₗ[R] T'.Ch) : Prop := ∀ b x, F (h.pair b x) = h'.pair b (f x)

variable {f : (cov Φ q).Ch →ₗ[R] (cov Φ' q').Ch} {F : T.Ch →ₗ[R] T'.Ch}

theorem exists_lifts (l : IsLoc h.ov.τ (car Φ q π) h'.ov.τ (car Φ' q' π') f) : ∃ F, h.Lifts h' f F :=
  h.exists_desc (h'.pair.compl₂ f) (fun γ b x => by simp only [LinearMap.compl₂_apply, l.eqv, h'.pair_τ])
    fun t b n x m => h'.pair_null b n _ (l.mem t x m)

variable {h h'}
theorem Lifts.deg (l : h.Lifts h' f F) (k : Deg e f) : Deg e F := fun n x => mem_of_deg F fun s x m len => by
  obtain ⟨n, a, b, e⟩ := h.exists_sum m
  rw [e, map_sum]
  exact sum_mem fun i _ => by rw [l]; exact mem_cast ((h'.isHom _).deg (k (of_mem len)))

theorem Lifts.isHom (l : h.Lifts h' f F) (k : IsHom e f) : IsHom e F :=
  ⟨l.deg k.deg, h.ind (fun b x => by rw [l, (h'.isHom b).comm, (h.isHom b).comm, l, k.comm]) fun x y a b => by simp only [map_add, a, b]⟩

theorem Lifts.exists_section (l : h.Lifts h' f F) (k : IsHom e f) (qi : IsQuasiIsomorphism f) (loc : IsLoc h.ov.τ (car Φ q π) h'.ov.τ (car Φ' q' π') f) :
    ∃ g G, h'.Lifts h g G ∧ IsHom (-e) g ∧ IsQuasiIsomorphism g ∧ IsLoc h'.ov.τ (car Φ' q' π') h.ov.τ (car Φ q π) g ∧ Htpy R 0 (F ∘ G) id := by
  obtain ⟨g, u, lg, lu, hg, du, eq⟩ := h'.ov.exists_section h.ov.isFam k qi loc
  obtain ⟨G, hG⟩ := h'.exists_lifts h lg
  obtain ⟨U, hU⟩ := h'.exists_lifts h' lu
  have : Htpy R 0 (f ∘ₗ g) (LinearMap.id (R := R)) := ⟨u, du, eq⟩
  refine ⟨g, G, hG, hg, ((IsEquiv.qis (f := LinearMap.id (R := R)) .id).htpy this.symm).of_comp_left qi k hg, lg, U, hU.deg du,
    h'.ind (fun b x => ?_) fun x y a b => ?_⟩
  · rw [comp_apply, id, hG, l, ← map_sub, eq, hU, (h'.isHom b).comm, (h'.isHom b).comm, hU, map_add]
  · simp only [comp_apply, id, map_add] at a b ⊢
    rw [add_sub_add_comm, a, b]; abel

theorem Lifts.isEquiv (l : h.Lifts h' f F) (k : IsHom e f) (qi : IsQuasiIsomorphism f) (loc : IsLoc h.ov.τ (car Φ q π) h'.ov.τ (car Φ' q' π') f) :
    IsEquiv R e F := by
  obtain ⟨g, G, lg, kg, qg, locg, a⟩ := l.exists_section k qi loc
  obtain ⟨f', F', lf, kf, -, -, b⟩ := lg.exists_section kg qg locg
  have hG := lg.isHom kg
  have a' : Htpy R 0 (G ∘ F ∘ G ∘ F') (G ∘ F') := ((a.left hG).right (lf.isHom kf)).cast (by omega)
  have b' : Htpy R 0 (G ∘ F ∘ G ∘ F') (G ∘ F) := ((b.left (l.isHom k)).left hG).cast (by omega)
  exact ⟨l.isHom k, G, hG, b'.symm.trans (a'.trans b), a⟩
end IsTens

variable (Ψ) in
def triv (M : Type) [AddCommGroup M] [Module R M] : Sys R L J M := ⟨Ψ.act, fun _ a => a, fun _ => ⊤, fun _ => ⊥⟩

theorem valid_triv (v : Ψ.Valid) : (triv Ψ M).Valid :=
  ⟨v.act_one, v.act_mul, v.free, fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => le_rfl,
    fun _ _ _ _ => le_rfl, fun _ _ _ h => h, fun _ _ _ h => h⟩

theorem isTrace_triv (v : Ψ.Valid) (j : J) : (cov (triv Ψ R) (.id L)).IsTrace 0 (fun s a => if s.length = 1 then a else 0) ⊤ := by
  have w : (cov (triv Ψ R) (.id L)).Valid := (valid_triv v).res _ Subtype.val_injective
  have act (γ) (s : List J) : s.map ((cov (triv Ψ R) (.id L)).act γ) = s := by rw [show γ = 1 from Subtype.ext γ.2, w.list_one]
  have mk (η : List J → R → (cov (triv Ψ R) (.id L)).Ch) (n : ∀ a, η [] a = 0) (l : ∀ s, LinOn (⊤ : Submodule R R) (η s)) :
      (cov (triv Ψ R) (.id L)).IsCo η := ⟨n, l, fun s a _ (m : a = 0) => m ▸ (l s).zero, fun γ s a _ _ => by rw [act]; rfl⟩
  have co : (cov (triv Ψ R) (.id L)).IsCo fun s a => if s.length = 1 then a else 0 :=
    ⟨by simp, fun s => by split_ifs <;> constructor <;> simp, fun s a _ (m : a = 0) => by simp [m], fun γ s a _ _ => by rw [act]; rfl⟩
  have lin := (isCo_of (cov (triv Ψ R) (.id L))).lin
  refine ⟨co, fun s n _ _ => if_neg n, fun _ _ _ => trivial, fun s a _ => ?_, fun x cy z => ?_, fun a _ => ⟨Sys.of _ [j] a, ?_, co.desc_of trivial⟩⟩
  · rcases s with _ | ⟨x, _ | ⟨y, _ | ⟨z, s⟩⟩⟩ <;> simp [cob_cons]
  · have k := mk (fun s a => if s = [] then 0 else Sys.of _ (j :: s) a) (by simp) fun s => by split_ifs; exacts [⟨by simp, by simp⟩, lin _]
    obtain ⟨H, hH⟩ : ∃ H : _ →ₗ[R] _, ∀ x : (cov (triv Ψ R) (.id L)).Ch,
        d (H x) + H (d x) = x - Sys.of _ [j] (Sys.desc _ (fun s a => if s.length = 1 then a else 0) x) := by
      refine ⟨Sys.desc _ fun s a => if s = [] then 0 else Sys.of _ (j :: s) a, Ch.ind (fun s a m => ?_) fun x y a b => ?_⟩
      · rw [k.desc_of m, k.desc_d w m, co.desc_of m]
        rcases s with _ | ⟨x, s⟩
        · simp
        · rw [if_neg (by simp), w.d_of trivial]
          cases s <;> simp [cob_cons]
      · simp only [map_add]
        rw [add_add_add_comm, a, b, (lin _).add _ trivial _ trivial]; abel
    exact ⟨H x, by simpa only [cy, z, map_zero, add_zero, of_zero, sub_zero] using hH x⟩
  · rw [w.d_of trivial]; simp [cob_cons]

theorem IsTens.isEquiv_cap [Nonempty J] (h : IsTens Ψ 𝒮 Φ q π V T μ) (le : ∀ s, 𝒮 ≤ Ψ.sub s) (ge : ∀ s, Ψ.sub s ≤ 𝒮 ⊔ Ψ.null s) {g : ℕ}
    {c₀ : List I → A → R} (tr : (cov Φ q).IsTrace g c₀ ⊤) (inv : ∀ γ t, ∀ a ∈ V, c₀ (t.map (Φ.act γ)) (Φ.ρ γ a) = c₀ t a)
    {c} (k : T.IsCap Ψ q π g c) (hc : ∀ t, ∀ a ∈ V, ∀ b ∈ 𝒮, c t (μ a b) = c₀ t a • b) : IsEquiv R (-g) (T.cap Ψ π g c) := by
  have h' : IsTens Ψ 𝒮 (triv Ψ R) (.id L) id ⊤ Ψ (LinearMap.lsmul R B) :=
    ⟨⟨valid_triv h.base, fun _ => rfl, fun _ => rfl, .of_equiv Submodule.topEquiv.symm, fun _ _ => rfl, surjective_id, surjective_id⟩,
      h.base, h.stable, h.base, rfl, fun γ a b => (h.base.lin γ).map_smul a b, fun s a _ b m => Submodule.smul_mem _ a (le s m),
      fun s a b m => Submodule.smul_mem _ a (by simpa using m),
      fun s => (ge s).trans (sup_le_sup_right (fun b m => by simpa using Submodule.apply_mem_map₂ (LinearMap.lsmul R B) (p := ⊤) (m := 1) trivial m) _),
      fun s n a b m => ⟨Unit, {()}, fun _ => ⟨1, trivial⟩, fun _ i => a i, fun i => by ext; simp, fun _ _ => by simpa using m⟩⟩
  have v := h.ov.vc
  have w := h'.ov.vc
  have mv {s} (t) {a} (m : a ∈ Φ.sub s) : a ∈ Φ.sub t := by rwa [h.ov.sub] at m ⊢
  have co : (cov Φ q).IsCocycle (cov (triv Ψ R) (.id L)) (fun γ => ⟨q γ, γ.2⟩) π g c₀ :=
    ⟨⟨fun γ => h.ov.eqv γ, fun t _ => tr.lin t, fun γ t _ a m => inv γ t a ((h.ov.sub t).le m), fun _ _ _ _ _ _ => trivial,
      fun s t _ _ a m n => tr.null t a (mv t m) ((h.ov.null t).ge ((h.ov.null s).le n))⟩, fun s t _ _ a m => tr.closed t a (mv t m)⟩
  have hom := co.isHom v w
  refine IsTens.Lifts.isEquiv (h := h) (h' := h') (fun b => ?_) hom ?_
    (h.ov.isLoc h'.ov.isFam.mono (fun γ s a m => ?_) fun s a m => ?_)
  · refine Ch.ind (fun s a m => ?_) fun x y a b => by simp only [map_add, a, b]
    rw [h.pair_of b m, k.cap_of h.valid h.base (h.mem' m b), co.cap_of v w m, h'.pair_of b trivial, hc _ a ((h.ov.sub s).le m) _ b.2]; rfl
  · have ε := isTrace_triv h.base (Classical.arbitrary J)
    have e (x) : Sys.desc _ (fun s a => if s.length = 1 then a else 0) ((cov Φ q).cap (cov (triv Ψ R) (.id L)) π g c₀ x) = Sys.desc _ c₀ x := by
      induction x using Ch.ind with
      | of s a m =>
        rw [co.cap_of v w m, ε.desc_of trivial, tr.desc_of m]
        by_cases l : s.length = g + 1
        · simp [l]
        · rw [tr.deg s l a m, if_neg (by simp; omega)]
      | add x y a b => simp only [map_add, a, b]
    have z : ∀ y, (cov (triv Ψ R) (.id L)).desc (fun s a => if s.length = 1 then a else 0) (d y) = 0 :=
      Ch.ind (fun s a m => (ε.desc_d w m).trans (ε.closed s a m)) fun x y a b => by simp only [map_add, a, b, add_zero]
    refine ⟨fun x y cy b => tr.inj x cy (by rw [← e, ← b, z]), fun y cy => ?_⟩
    obtain ⟨x, cx, hx⟩ := tr.surj (Sys.desc _ (fun s a => if s.length = 1 then a else 0) y) trivial
    obtain ⟨u, hu⟩ := ε.inj ((cov Φ q).cap _ π g c₀ x - y) (by rw [map_sub, hom.comm, cx, cy, map_zero, sub_zero]) (by rw [map_sub, e, hx, sub_self])
    exact ⟨x, u, cx, by rw [hu, add_sub_cancel]⟩
  · rw [co.cap_of v w m, co.cap_of v w (h.ov.valid.sub_act γ s a m)]
    refine Eq.trans ?_ ((h'.ov.τ_spec (q γ)).2 _ _).symm
    rw [List.length_map, ← List.map_take, ← List.map_drop, inv _ _ a ((h.ov.sub s).le m), h.ov.list]; rfl
  · rw [co.cap_of v w m]
    exact of_mem_car (by rw [List.map_id]; exact List.map_subset _ (List.take_subset _ _)) _
end ArtinAllFields.Ch.Split
