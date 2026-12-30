import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.UnipotentRadical.Annihilation.SheafEigenvectors
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.UnipotentRadical.Annihilation.LatticeDilation
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.UnipotentRadical.SmoothCochainsDefs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂.RadicalAnnihilation
open Filter Function _root_.ArtinAllFields.Ch SmoothCohomology
open ArtinSoluble.Z.K (cob_map map_cob cobHom)

theorem eqv_choice {Γ T C : Type} [AddGroup Γ] [AddAction Γ T] [AddAction Γ C] (P : T → C → Prop) (inv : ∀ (γ : Γ) t c, P t c → P (γ +ᵥ t) (γ +ᵥ c))
    (ex : ∀ t, ∃ c, P t c ∧ ∀ γ : Γ, γ +ᵥ t = t → γ +ᵥ c = c) : ∃ b : T → C, (∀ t, P t (b t)) ∧ ∀ (γ : Γ) t, b (γ +ᵥ t) = γ +ᵥ b t := by
  obtain ⟨r, a, b⟩ : ∃ r : T → T, (∀ t, ∃ γ : Γ, γ +ᵥ r t = t) ∧ ∀ (γ : Γ) t, r (γ +ᵥ t) = r t :=
    ⟨fun t => (Quotient.mk (AddAction.orbitRel Γ T) t).out, fun t => (AddAction.orbitRel Γ T).symm (Quotient.mk_out t), fun γ t => congrArg Quotient.out (Quotient.sound ⟨γ, rfl⟩)⟩
  choose g a using a
  choose c h st using ex
  refine ⟨fun t => g t +ᵥ c (r t), fun t => by simpa only [a] using inv (g t) _ _ (h (r t)), fun γ t => ?_⟩
  have := st (r t) (-g (γ +ᵥ t) + (γ + g t)) (by rw [add_vadd, add_vadd, a, neg_vadd_eq_iff, ← b γ, a])
  rw [add_vadd, add_vadd, neg_vadd_eq_iff] at this
  simp only [b, this]

variable {p q : ℕ} {R Q N B ι : Type} [CommRing R] [Group Q] [TopologicalSpace Q] [AddCommGroup N] [AddCommGroup B] [Module R B] {ν : AddChar N Q} {X : Rep.{0} R Q}

variable (ν X) in
def ofL (s : List N) : X →ₗ[R] (sys ν X).Ch :=
  ⟨⟨Sys.of _ s, fun _ _ => ((sys ν X).isCo_of.lin s).add _ trivial _ trivial⟩, fun _ _ => ((sys ν X).isCo_of.lin s).smul _ _ trivial⟩

theorem ofL_translate (t : N) (s : List N) (x) : ofL ν X (s.map (t + ·)) (X.ρ (ν t) x) = ofL ν X s x := (sys ν X).isCo_of.inv (.ofAdd t) s x trivial trivial

variable (h : IsRad p ν) (L : (sys ν X).Ch →ₗ[R] B)

theorem conj_add (g s t) : h.conj g (s + t) = h.conj g s + h.conj g t := h.inj (by simp [h.ν_conj, ν.map_add_eq_mul])

variable (ν) in
def IsEig (a : Q) (χ : Rˣ) (S : Set X) : Prop := ∃ t, ∀ x ∈ S, X.ρ (ν t * a) x = χ.1 • x

theorem IsEig.move {a χ} {S T : Set X} (e : IsEig ν a χ T) (h : IsRad p ν) (cen : ∀ g, ∃ t, a * g = g * a * ν t) {g} (m : S.MapsTo (X.ρ g) T) : IsEig ν a χ S := by
  obtain ⟨⟨t, e⟩, u, c⟩ := And.intro e (cen g)
  refine ⟨h.conj g⁻¹ t + h.conj a u, fun x k => (X.ρ.apply_bijective g).1 ?_⟩
  rw [map_smul, ← e _ (m k)]
  simp only [← Module.End.mul_apply, ← map_mul]
  congr 2; simp [ν.map_add_eq_mul, h.ν_conj, mul_assoc, c]

variable (q) in
structure Divides (a b : Q) (χ : Rˣ) : Prop where
  dil : ∀ t, h.conj a t = q • (h.conj b t - t) + t
  dvd : ∃ L' : (sys ν X).Ch →ₗ[R] B, (∀ w, L' (d w) = 0) ∧ ∀ w, L w = L' (h.act X a w) - χ.1 • L' w

variable {L} (q0 : q ≠ 0) (hq : (q : R) = 0) {a b : ι → Q} {χ ψ : ι → Rˣ} (dv : ∀ i, Divides q h L (a i) (b i) (χ i))
include q0 hq dv

theorem exact_piece {Γ M : Type} [AddCommGroup Γ] [Module.Finite ℤ Γ] [AddCommGroup M] [Module R M] (f : Γ →+ N) (inj : Injective f) (σ : Γ → M →ₗ[R] M)
    (e : M →ₗ[R] X) (he : ∀ γ x, X.ρ (ν (f γ)) (e (σ γ x)) = e x) {i} (ea : IsEig ν (a i) (χ i) (.range e)) (eb : IsEig ν (b i) (ψ i) (.range e)) :
    (fun s => L ∘ₗ ofL ν X s ∘ₗ e) ∈ (eqv (fun γ => (LinearMap.lcomp R B (σ γ)).toAddMonoidHom) (f · + ·)).map cobHom := by
  have := h.free
  have := inj.isAddTorsionFree f
  obtain ⟨dil, L', cl, hL⟩ := dv i
  obtain ⟨⟨t, ea⟩, t', eb⟩ := And.intro ea eb
  rw [Set.forall_mem_range] at ea eb
  have triv (γ x) : X.ρ (ν (h.conj (b i) (f γ) - f γ)) (e x) = e x := (ψ i).isUnit.smul_left_cancel.1 <| by
    rw [← eb, ← he γ x, ← map_smul, ← map_smul, ← eb]
    simp only [← Module.End.mul_apply, ← map_mul, ← mul_assoc, ← ν.map_add_eq_mul, ← add_assoc, sub_add_cancel]
    rw [add_comm, ν.map_add_eq_mul, h.ν_conj]; simp
  obtain ⟨c, pc, dc⟩ := dilate (H := M →ₗ[R] B) (τ := fun γ => (LinearMap.lcomp R B (σ γ)).toAddMonoidHom) (c := fun s => (χ i).1 • L' ∘ₗ ofL ν X s ∘ₗ e) q0
    (fun x => by rw [← Nat.cast_smul_eq_nsmul R, hq, zero_smul]) inj (.mk' (fun γ => h.conj (b i) (f γ) - f γ) fun _ _ => by rw [map_add, conj_add, add_sub_add_comm])
    ⟨by ext; simp [ofL, Sys.of_nil], fun γ s => by ext x; simp [← ofL_translate (f γ) s, he]⟩
    (by
      ext s x
      refine (map_cob (LinearMap.applyₗ (R := R) x) _ s).trans ((map_cob ((χ i).1 • L') ((sys ν X).of · (e x)) s).symm.trans ?_)
      rw [← valid.d_of (by trivial)]; simp [cl])
    (fun γ => by ext s x; simp [pull_apply, ← ofL_translate (h.conj (b i) (f γ) - f γ) s, triv]) (u := fun x => t + h.conj (a i) x)
    fun γ x => by rw [conj_add, dil (f γ), AddMonoidHom.mk'_apply]; abel
  refine ⟨c, pc, dc.trans ?_⟩
  ext s x
  have : h.act X (a i) (ofL ν X s (e x)) = _ := (h.act_of _ _ _).trans (ofL_translate t _ _).symm
  rw [← Module.End.mul_apply (X.ρ _), ← map_mul, ea] at this
  simp [hL, this, pull_apply, comp_def]

theorem exact_sum (Λ : Submodule ℤ N) (fg : Λ.FG) (M : Submodule R X) (st : ∀ γ : Λ, ∀ x ∈ M, X.ρ (ν γ) x ∈ M) {m : Multiset (Module.End R X)}
    (inv : ∀ γ : Λ, m.map (conj X.ρ (ν γ)) = m) (good : ∀ e ∈ m, ∃ i, IsEig ν (a i) (χ i) (e '' M) ∧ IsEig ν (b i) (ψ i) (e '' M)) (sum : ∀ x : M, m.sum x.1 = x) :
    ∃ c : List N → M →ₗ[R] B, c [] = 0 ∧ (∀ (γ : Λ) (s : List N) (x : M), c (s.map (γ.1 + ·)) ⟨_, st γ x x.2⟩ = c s x) ∧ ∀ s x, cob (c · x) s = L (ofL ν X s x) := by
  have := Module.Finite.iff_fg.2 fg
  obtain ⟨σ, hσ⟩ : ∃ σ : Λ → M →ₗ[R] M, ∀ γ x, (σ γ x).1 = X.ρ (ν γ) x := ⟨fun γ => (X.ρ _).restrict (st γ), fun _ _ => rfl⟩
  have σ0 (x) : σ 0 x = x := Subtype.ext (by simp [hσ])
  have σσ (γ δ x) : σ γ (σ δ x) = σ (γ + δ) x := Subtype.ext (by simp [hσ, ν.map_add_eq_mul])
  obtain ⟨_, u⟩ : ∃ _ : AddAction Λ (Module.End R X), ∀ (γ : Λ) (e : Module.End R X), γ +ᵥ e = conj X.ρ (ν γ) e :=
    ⟨{ vadd := fun γ => conj X.ρ (ν γ), zero_vadd := fun e => show conj X.ρ _ e = e by ext; simp,
       add_vadd := fun _ _ e => show conj X.ρ _ e = conj X.ρ _ (conj X.ρ _ e) by ext; simp [ν.map_add_eq_mul] }, fun _ _ => rfl⟩
  let w (γ : Λ) : (List N → M →ₗ[R] B) →+ List N → M →ₗ[R] B := .mk' (fun c s => c (s.map (-γ.1 + ·)) ∘ₗ σ (-γ)) fun _ _ => rfl
  let _ : AddAction Λ (List N → M →ₗ[R] B) :=
    { vadd := fun γ => w γ, zero_vadd := fun c => show w 0 c = c by ext; simp [w, σ0],
      add_vadd := fun _ _ c => show w _ c = w _ (w _ c) by ext; simp [w, σσ, comp_def, add_assoc] }
  let Ψ : Module.End R X →+ List N → M →ₗ[R] B := .mk' (fun e s => L ∘ₗ ofL ν X s ∘ₗ e ∘ₗ M.subtype) fun _ _ => by ext; simp
  obtain ⟨c, pc, ec⟩ := eqv_choice (Γ := Λ) (fun e (c : List N → M →ₗ[R] B) => e ∈ m → c [] = 0 ∧ cobHom c = Ψ e) (fun γ e c k n => by
      obtain ⟨z, k⟩ := k (by rw [← neg_vadd_vadd γ e, u (-γ), ← inv (-γ)]; exact Multiset.mem_map_of_mem _ n)
      refine ⟨congrArg (· ∘ₗ σ (-γ)) z, funext fun s => (map_cob (LinearMap.lcomp R B (σ (-γ))) (pull (-γ.1 + ·) c) s).symm.trans ?_⟩
      rw [← ArtinSoluble.Z.K.cobHom_apply, cob_pull, k, u]
      ext x
      simp [Ψ, pull_apply, hσ, ← ofL_translate (-γ.1) s, ν.map_neg_eq_inv]) fun e => by
    by_cases n : e ∈ m
    swap; · exact ⟨0, n.elim, fun _ _ => rfl⟩
    obtain ⟨i, ea, eb⟩ := good e n
    rw [Set.image_eq_range] at ea eb
    let Γ := (AddAction.stabilizer Λ e).toIntSubmodule
    obtain ⟨c, pc, dc⟩ := exact_piece h q0 hq dv (Λ.subtype ∘ₗ Γ.subtype).toAddMonoidHom (Subtype.val_injective.comp Subtype.val_injective) (fun γ => σ (-γ.1))
      (e ∘ₗ M.subtype) (fun γ x => by simpa [hσ, ν.map_neg_eq_inv] using LinearMap.congr_fun ((u γ.1 e).symm.trans γ.2) x.1) ea eb
    exact ⟨c, fun _ => ⟨pc.1, dc⟩, fun γ k => funext fun s => LinearMap.ext fun x => (LinearMap.congr_fun (pc.2 (-⟨γ, k⟩) s) (σ (-γ) x)).trans (by simp [σσ, σ0])⟩
  refine ⟨(m.map c).sum, ?_, fun γ s x => ?_, fun s x => ?_⟩
  · rw [Pi.multiset_sum_apply, Multiset.map_map]; exact Multiset.sum_eq_zero (Multiset.forall_mem_map_iff.2 fun e n => (pc e n).1)
  · have : w (-γ) (m.map c).sum = (m.map c).sum := by
      conv_rhs => rw [← inv (-γ)]
      simp only [map_multiset_sum, Multiset.map_map, comp_def, ← u, ec]; rfl
    simpa [w, ← hσ] using LinearMap.congr_fun (congrFun this s) x
  · have : cobHom (m.map c).sum = Ψ m.sum := by
      rw [map_multiset_sum, map_multiset_sum, Multiset.map_map]; exact congrArg _ (Multiset.map_congr rfl fun e n => (pc e n).2)
    rw [← sum x]
    exact (map_cob (LinearMap.applyₗ (R := R) x) (m.map c).sum s).symm.trans (LinearMap.congr_fun (congrFun this s) x)

theorem IsSheaf.kills [Finite ι] {𝒦} (sh : IsSheaf X.ρ 𝒦) (sep : ∀ x, (∀ k ∈ 𝒦, x ∈ k) → x = 0) (H : ℕ → Subgroup Q) (orb : ∀ n x, ((X.ρ · x) '' H n).Finite)
    (all : ∀ t, ∀ᶠ n in atTop, ν t ∈ H n) (mem : ∀ n i, a i ∈ H n ∧ b i ∈ H n) (ca : ∀ i g, ∃ t, a i * g = g * a i * ν t) (cb : ∀ i g, ∃ t, b i * g = g * b i * ν t)
    (fix : ∀ k ∈ 𝒦, ∃ i, (∃ t, ∀ x, X.ρ (ν t * a i) x - (χ i).1 • x ∈ k) ∧ ∃ t, ∀ x, X.ρ (ν t * b i) x - (ψ i).1 • x ∈ k) {w} (z : d w = 0) : L w = 0 := by
  have (j : Finset N × Finset X) : ∃ c : List N → X → B, (∀ x, c [] x = 0) ∧ ∀ s, ∀ x ∈ j.2, (∀ y ∈ j.2, c s (x + y) = c s x + c s y) ∧ (∀ r : R, c s (r • x) = r • c s x) ∧
      (∀ t ∈ j.1, c (s.map (t + ·)) (X.ρ (ν t) x) = c s x) ∧ cob (c · x) s = L (ofL ν X s x) := by
    obtain ⟨n, hn⟩ := eventually_atTop.1 (j.1.eventually_all.2 fun t _ => all t)
    have le (i) (γ : Submodule.span ℤ (j.1 : Set N)) : ν γ ∈ H (n + i) := Submodule.span_induction (p := fun t _ => ν t ∈ H (n + i)) (hn _ le_self_add) (by simp)
      (fun _ _ _ _ a b => ν.map_add_eq_mul .. ▸ mul_mem a b) (fun k t _ a => ν.map_zsmul_eq_zpow k t ▸ zpow_mem a k) γ.2
    set F := ⋃ x ∈ (j.2 : Set X), (X.ρ · x) '' H n
    obtain ⟨m, inv, good, sum⟩ := sh.exists_sum sep ((Set.finite_range χ).union (Set.finite_range ψ)) (Good := fun S => ∃ i, IsEig ν (a i) (χ i) S ∧ IsEig ν (b i) (ψ i) S)
      (fun g S T m => .imp fun i e => ⟨e.1.move h (ca i) m, e.2.move h (cb i) m⟩) (fun i => H (n + i)) (fun _ => orb _) (fun k m => by
        obtain ⟨i, ⟨t, u⟩, t', v⟩ := fix k m
        obtain ⟨l, ge, e, e'⟩ := ((eventually_ge_atTop n).and ((all t).and (all t'))).exists
        obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le ge
        exact ⟨l, i, ⟨t, fun x k => k _ (mul_mem e (mem _ i).1) _ (.inl ⟨i, rfl⟩) u⟩, t', fun x k => k _ (mul_mem e' (mem _ i).2) _ (.inr ⟨i, rfl⟩) v⟩)
      (F := F) (j.2.finite_toSet.biUnion fun x _ => orb n x)
    have sp {a χ} {e : Module.End R X} : IsEig ν a χ (e '' F) → IsEig ν a χ (e '' Submodule.span R F) := Exists.imp fun t k =>
      Set.forall_mem_image.2 (LinearMap.eqOn_span (f := X.ρ (ν t * a) * e) (g := χ.1 • e) fun x m => k _ ⟨x, m, rfl⟩)
    have st (γ : Submodule.span ℤ (j.1 : Set N)) : Submodule.span R F ≤ (Submodule.span R F).comap (X.ρ (ν γ)) := Submodule.span_le.2 <| Set.iUnion₂_subset fun x k =>
      Set.image_subset_iff.2 fun g m => Submodule.subset_span (Set.mem_iUnion₂.2 ⟨x, k, _, mul_mem (le 0 γ) m, by simp⟩)
    obtain ⟨c, nil, e, dc⟩ := exact_sum h q0 hq dv _ ⟨j.1, rfl⟩ (.span R F) (fun γ _ k => st γ k) (fun γ => inv _ (le · γ)) (fun e k => (good e k).imp fun _ => .imp sp sp)
      fun x => LinearMap.eqOn_span (f := m.sum) (g := .id) sum x.2
    have su {x} (k : x ∈ j.2) : x ∈ Submodule.span R F := Submodule.subset_span (Set.mem_iUnion₂.2 ⟨x, k, 1, one_mem _, by simp⟩)
    refine ⟨fun s x => if k : x ∈ Submodule.span R F then c s ⟨x, k⟩ else 0, by simp [nil], fun s x k => ?_⟩
    simp only [dif_pos (su k)]
    exact ⟨fun y l => by rw [dif_pos (su l), ← map_add]; exact dif_pos _, fun r => by rw [← map_smul]; exact dif_pos _,
      fun t l => (dif_pos _).trans (e ⟨t, Submodule.subset_span l⟩ s ⟨x, su k⟩), dc s _⟩
  choose c nil hc using this
  let l : Filter (Finset N × Finset X) := atTop ×ˢ atTop
  have ev {T : Type} (x : T) : ∀ᶠ s : Finset T in atTop, x ∈ s := (eventually_ge_atTop {x}).mono fun _ => Finset.singleton_subset_iff.1
  have k (s x) := (((ev x).prod_inr (atTop : Filter (Finset N))).mono fun j => hc j s x)
  have co : (sys ν X).IsCo fun s x => (Germ.ofFun (c · s x) : Germ l B) := ⟨fun x => Germ.coe_eq.2 (.of_forall (nil · x)),
    fun s => ⟨fun x _ y _ => Germ.coe_eq.2 (((k s x).and ((ev y).prod_inr _)).mono fun _ h => h.1.1 y h.2), fun r x _ => Germ.coe_eq.2 ((k s x).mono fun _ h => h.2.1 r)⟩,
    fun s x _ (z : x = 0) => Germ.coe_eq.2 ((k s x).mono fun _ h => by simpa [z] using h.2.1 0),
    fun γ s x _ _ => Germ.coe_eq.2 (((k s x).and ((ev γ.toAdd).prod_inl _)).mono fun _ h => h.1.2.2.1 _ h.2)⟩
  let C : B →ₗ[R] Germ l B := ⟨⟨Germ.const, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : Module.End R (sys ν X).Ch, ∀ w, D w = d w := ⟨Sys.desc _ fun s a => cob ((sys ν X).of · a) s, fun _ => rfl⟩
  have : ((sys ν X).desc fun s x => (Germ.ofFun (c · s x) : Germ l B)) ∘ₗ D = C ∘ₗ L := Sys.hom_ext fun s _ x m => by
    simp only [LinearMap.comp_apply, hD, valid.d_of m, map_cob, fun t => co.desc_of (s := t) (a := x) trivial]
    exact (map_cob (Germ.coeAddHom l) (fun t j => c j t x) s).symm.trans (Germ.coe_eq.2 ((k s x).mono fun _ h => (ArtinSoluble.Z.K.cob_apply ..).trans h.2.2.2))
  have := LinearMap.congr_fun this w
  rw [LinearMap.comp_apply, hD, z, map_zero] at this
  exact (Germ.const_inj (l := l)).1 this.symm

end ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂.RadicalAnnihilation
