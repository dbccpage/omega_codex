import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Extension.TwistApproximation
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Extension.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Boundary.AnalyticCoordinates
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Sections
noncomputable section
namespace ArtinSoluble.L.Multivectors.MultivectorExtension
open Filter Topology Chars Blk
variable {p : ℕ} [Fact p.Prime] {N : ℕ} {C A R : Type} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K]
  [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C]
  [NormedCommRing A] [NormedAlgebra (PadicAlgCl p) A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] [NormedAlgebra C A]
  [IsAlgClosed C] [FiniteDimensional C A] [IsLocalRing A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A]
  [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [IsScalarTower (PadicAlgCl p) C A]
  [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormedAlgebra ℂ_[p] R] [IsScalarTower (PadicAlgCl p) ℂ_[p] R]
  [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R] [FiniteDimensional ℂ_[p] R] [IsLocalRing R] [Algebra R A] [IsScalarTower ℂ_[p] R A]
  [(retr ℂ_[p] C).NeBot] {U U' : Set (Chars Kˣ ℂ_[p])} {Ψ : Chars Kˣ C} {x : (C → ℂ_[p]) → Chars Kˣ ℂ_[p]}

variable (U Ψ x) in
structure To : Prop where
  aff : Affinoid U
  lim : IsTwistLimit x Ψ
  mem : ∀ᶠ ρ in retr ℂ_[p] C, x ρ ∈ U

theorem above {G : Type} [CommGroup G] [TopologicalSpace G] {Y : Set (Chars G C)} (ν : Chars Kˣ C) (φ : Kˣ →ₜ* G)
    (h : ∀ χ ∈ Y, ∃ x, To U (ν * χ.comp φ) x) : Above (monomials Kˣ ℂ_[p]) (monomials G C) U Y fun χ => To U (ν * χ.comp φ) :=
  ⟨h, fun _ _ _ h => h.mem, by
    rintro _ ⟨g, rfl⟩
    exact ⟨_, (Approx.apply (φ g)).unif.map (ContinuousLinearMap.mul C C (ν g)), fun _ _ _ h => h.lim g⟩⟩

theorem To.above (h : To U Ψ x) : Above (monomials Kˣ ℂ_[p]) ⊥ U {()} fun _ => To U Ψ :=
  ⟨fun _ _ => ⟨x, h⟩, fun _ _ _ h => h.mem, by rintro _ ⟨g, rfl⟩; exact ⟨_, .const _, fun _ _ _ h => h.lim g⟩⟩

theorem To.scalar (h : To U Ψ x) {g : Chars Kˣ ℂ_[p] → ℂ_[p]} (a : Approx U g) : ∃ c, ∀ x, To U Ψ x → IsScalarLimit (fun ρ => g (x ρ)) c :=
  let ⟨_, _, l⟩ := h.above.scalar a.unif; ⟨_, l () rfl⟩

variable (p R A) in
def incl : R →L[ℂ_[p]] A := LinearMap.toContinuousLinearMap (IsScalarTower.toAlgHom ℂ_[p] R A).toLinearMap

section
variable {S : Fn p R (monomials Kˣ ℂ_[p]) U} {e : S.R →+* A} {β : Kˣ →ₜ* Rˣ} {δ : Kˣ →ₜ* Aˣ} {η : Kˣ →ₜ* S.Rˣ}

variable (S Ψ e) in
def IsEv : Prop := ∀ x, To U Ψ x → ∀ r, Lim (fun ρ => algebraMap R A (S.ev (x ρ) r)) (e r)

variable (S A) in
theorem To.exists_ev (h : To U Ψ x) : ∃ e : S.R →+* A, IsEv Ψ S e := by
  have this (r) : ∃ a, ∀ x, To U Ψ x → Lim (fun ρ => algebraMap R A (S.ev (x ρ) r)) a :=
    let ⟨_, _, l⟩ := h.above.extend ((S.hol r).map (incl p A R)); ⟨_, l () rfl⟩
  choose e l using this
  have k (r) := l r x h
  exact ⟨.mk' ⟨⟨e, (k 1).eq (.const 1) (by simp)⟩, fun a b => (k _).eq ((k a).mul (k b)) (by simp)⟩
    fun a b => (k _).eq ((k a).add (k b)) (by simp), fun x h r => l r x h⟩

theorem IsEv.lin (k : IsEv Ψ S e) (h : To U Ψ x) : IsLin p e := fun a => (k x h _).eq (.const _) (.of_forall fun _ => by
  rw [S.lin, IsScalarTower.algebraMap_apply _ ℂ_[p] R, ← IsScalarTower.algebraMap_apply ℂ_[p] R A, IsScalarTower.algebraMap_apply ℂ_[p] C A,
    ← IsScalarTower.algebraMap_apply _ ℂ_[p] C, ← IsScalarTower.algebraMap_apply])

theorem IsEv.le (k : IsEv Ψ S e) (h : To U Ψ x) (r) : ‖e r‖ ≤ ‖incl p A R‖ * ‖r‖ :=
  (k x h r).norm_le (.of_forall fun _ => (incl p A R).le_opNorm_of_le (S.le_norm _ r))

variable (β Ψ δ) in
def IsTw : Prop := ∀ u, (δ u : A) = algebraMap R A (β u) * algebraMap C A (Ψ u)

theorem IsEv.spec (k : IsEv Ψ S e) (h : To U Ψ x) (u : S.IsUniversalCharacter₂ η (twist β (.id _))) (t : IsTw Ψ β δ) : Spec e η δ :=
  ⟨(k.lin h).isHom (AddMonoidHomClass.continuous_of_bound e _ (k.le h)), fun a => by
    rw [t]
    refine (k x h _).eq (.mul (.const _) ((h.lim a).lim A)) (h.mem.mono fun _ m => ?_)
    rw [(u _ m).eq, twist_apply, map_mul, ← IsScalarTower.algebraMap_apply]; rfl⟩

theorem To.model (h : To U Ψ x) (t : IsTw Ψ β δ) :
    ∃ (S : Fn p R (monomials Kˣ ℂ_[p]) U) (η : _) (e : _), S.IsUniversalCharacter₂ η (twist β (.id _)) ∧ IsEv Ψ S e ∧ Spec e η δ := by
  obtain ⟨S, η, u⟩ := (isFam_twist h.aff β (.id _)).exists_fn ⟨_, h.mem.exists.choose_spec⟩
  obtain ⟨e, k⟩ := h.exists_ev A S
  exact ⟨S, η, e, u, k, k.spec h u t⟩

variable (β) in
abbrev TwistSections₂ : Type := ∀ ψ : Chars Kˣ ℂ_[p], H (twist β (.id _) ψ)

variable {s s' : TwistSections₂ β} {y y' : H δ}

variable (U Ψ s y) in
def Val : Prop := ∃ (S : Fn p R (monomials Kˣ ℂ_[p]) U) (η : _) (e : _) (u : S.IsUniversalCharacter₂ η (twist β (.id _))) (_ : IsEv Ψ S e) (sp : Spec e η δ)
  (c : H η), (∀ ψ m, (u ψ m).map c = s ψ) ∧ sp.map c = y

theorem Val.isSec (v : Val U Ψ s y) : IsSec (monomials Kˣ ℂ_[p]) U s := let ⟨_, _, _, u, _, _, c, a, _⟩ := v; u.isSec c a

theorem Val.cls (v : Val U' Ψ s y) (sub : U ⊆ U') (aff : Affinoid U') (h : To U Ψ x) (u : S.IsUniversalCharacter₂ η (twist β (.id _))) (k : IsEv Ψ S e) (sp : Spec e η δ) :
    ∃ c : H η, (∀ ψ m, (u ψ m).map c = s ψ) ∧ sp.map c = y := by
  obtain ⟨S', η', e', u', k', sp', c, a, rfl⟩ := v
  obtain ⟨f, hc, hf⟩ := S.exists_hom S'.ev (fun r => (S'.hol r).mono sub) fun ε hε =>
    (tendsto_norm_zero.eventually_le_const hε).mono fun r h x _ => (S'.le_norm x r).trans h
  have m : Spec f η' η := ⟨IsLin.isHom (fun a => S.ext fun x hx => by rw [hf _ x hx, S'.lin, S.lin]) hc,
    fun v => S.ext fun x hx => by rw [hf _ x hx, (u' x (sub hx)).eq, (u x hx).eq]⟩
  exact ⟨m.map c, fun x hx => ((u x hx).map_map m (u' x (sub hx)) (hf · x hx) c).trans (a x (sub hx)), sp.map_map m sp'
    (fun r => (k x h _).eq (k' x ⟨aff, h.lim, h.mem.mono fun _ m => sub m⟩ r) (h.mem.mono fun _ m => by rw [hf _ _ m])) c⟩

theorem Val.mono (v : Val U' Ψ s y) (sub : U ⊆ U') (aff : Affinoid U') (h : To U Ψ x) (t : IsTw Ψ β δ) : Val U Ψ s y :=
  let ⟨S, η, e, u, k, sp⟩ := h.model t; ⟨S, η, e, u, k, sp, v.cls sub aff h u k sp⟩

theorem Val.add (v : Val U Ψ s y) (w : Val U Ψ s' y') (h : To U Ψ x) : Val U Ψ (s + s') (y + y') := by
  obtain ⟨S, η, e, u, k, sp, c, a, rfl⟩ := v
  obtain ⟨d, b, rfl⟩ := w.cls le_rfl h.aff h u k sp
  exact ⟨S, η, e, u, k, sp, c + d, fun ψ m => by rw [map_add, a ψ m, b ψ m]; rfl, map_add ..⟩

theorem To.span (h : To U Ψ x) (hp : p ≠ 2) (t : IsTw Ψ β δ) (o : AvoidsH2Collisions δ) : Submodule.span A {y : H δ | ∃ s : TwistSections₂ β, Val U Ψ s y} = ⊤ := by
  obtain ⟨S, η, e, u, k, sp⟩ := h.model t
  exact eq_top_mono (Submodule.span_mono (Set.range_subset_iff.2 fun c => (u.exists_sec c).imp fun s a => ⟨S, η, e, u, k, sp, c, a.2, rfl⟩))
    (sp.span_eq_top hp (k.lin h) o)

theorem To.val_exp (h : To U Ψ x) (hp : p ≠ 2) (t : IsTw Ψ β δ) (Fr : Frame K) {σ : Emb p K} {n : ℕ} (n0 : 0 < n)
    (w : ∀ ψ ∈ U, wt (twist β (.id _) ψ) σ = n) : Val U Ψ (β := β) (fun _ => Fr.exp _ σ) (Fr.exp δ σ) := by
  obtain ⟨S, η, e, u, k, sp⟩ := h.model t
  have pos : Pos η σ := ⟨n, n0, S.ext fun x hx => by rw [← (u x hx).wt_eq (S.lin x), w x hx, map_natCast]⟩
  exact ⟨S, η, e, u, k, sp, _, fun ψ _ => Fr.map_exp hp _ (S.lin ψ) pos, Fr.map_exp hp _ (k.lin h) pos⟩

theorem To.exists_linear (h : To U Ψ x) (hp : p ≠ 2) (t : IsTw Ψ β δ) (o : AvoidsH2Collisions δ) (L : ∀ ρ, H (twist β (.id _) (x ρ)) →ₗ[R] A)
    (hL : ∀ s : TwistSections₂ β, IsSec (monomials Kˣ ℂ_[p]) U s → ∃ a, Lim (fun ρ => L ρ (s _)) a) :
    ∃ l : H δ →ₗ[A] A, ∀ (s : TwistSections₂ β) y, Val U Ψ s y → Lim (fun ρ => L ρ (s _)) (l y) := by
  obtain ⟨S, η, e, u, k, sp⟩ := h.model t
  choose s hs es using u.exists_sec
  choose f hf using fun c => hL _ (hs c)
  have add (c d) : f (c + d) = f c + f d := (hf _).eq ((hf c).add (hf d)) (h.mem.mono fun _ m => by simp only [← es _ _ m, map_add])
  have smul (r : S.R) (c) : f (r • c) = e r * f c := (hf _).eq ((k x h r).mul (hf c)) (h.mem.mono fun _ m => by
    rw [← es _ _ m, ← es _ _ m, LinearMap.map_smulₛₗ, LinearMap.map_smul, Algebra.smul_def])
  obtain ⟨l, hl⟩ : ∃ l : H δ →ₗ[A] A, ∀ c, l (sp.map c) = f c := by
    let _ := e.toAlgebra
    obtain ⟨E, hE⟩ := Spec.exists_baseChange (S := A) hp sp (k.lin h) o
    refine ⟨LinearMap.liftBaseChange A (⟨⟨f, add⟩, smul⟩ : H η →ₗ[S.R] A) ∘ₗ E.symm.toLinearMap, fun c => ?_⟩
    rw [← show E (1 ⊗ₜ c) = sp.map c from (hE 1 c).trans (one_smul _ _)]
    simp
  refine ⟨l, fun s' y v => ?_⟩
  obtain ⟨c, a, rfl⟩ := v.cls le_rfl h.aff h u k sp
  exact hl c ▸ (hf c).congr (h.mem.mono fun _ m => by rw [← es _ _ m, a _ m])

theorem exists_twistSections_values (hp : p ≠ 2) {Y : Set (Chars Kˣ C)} (hY : Affinoid Y) (ν : Chars Kˣ C) (h : ∀ ψ ∈ Y, ∃ x, To U (ν * ψ) x)
    {δ : Chars Kˣ C → Kˣ →ₜ* Aˣ} (t : ∀ ψ, IsTw (ν * ψ) β (δ ψ)) {ψ₀} (m₀ : ψ₀ ∈ Y) (o : AvoidsH2Collisions (δ ψ₀)) :
    ∃ T : Set (∀ ψ, H (δ ψ)), (∀ y ∈ T, IsSec (monomials Kˣ C) Y y) ∧ Submodule.span A ((· ψ₀) '' T) = ⊤ ∧
      ∀ y ∈ T, ∃ s : TwistSections₂ β, ∀ ψ ∈ Y, Val U (ν * ψ) s (y ψ) := by
  classical
  have ab := above ν (.id _) h
  choose x hx using h
  obtain ⟨S, η, e₀, u, -⟩ := (hx ψ₀ m₀).model (t ψ₀)
  have : Nonempty (S.R →+* A) := ⟨e₀⟩
  choose! e k using fun ψ m => (hx ψ m).exists_ev A S
  have sp (ψ m) := (k ψ m).spec (hx ψ m) u (t ψ)
  refine ⟨.range fun c ψ => if m : ψ ∈ Y then (sp ψ m).map c else 0, Set.forall_mem_range.2 fun c => ?_, ?_, Set.forall_mem_range.2 fun c =>
    (u.exists_sec c).imp fun s a ψ m => ⟨S, η, _, u, k ψ m, sp ψ m, c, a.2, by simp only [dif_pos m]⟩⟩
  · refine ⟨S.R, S.ring, S.alg, S.one, S.ultra, S.complete, e, _, η, c, hY.unif, fun r => ?_,
      fun ψ m => ⟨(k ψ m).lin (hx ψ m), (k ψ m).le (hx ψ m), sp ψ m, by simp only [dif_pos m]⟩⟩
    obtain ⟨F, a, l⟩ := ab.extend ((S.hol r).map (incl p A R))
    exact a.congr fun ψ m => (l ψ m _ (hx ψ m)).unique (k ψ m _ (hx ψ m) r)
  · simp only [← Set.range_comp', dif_pos m₀]
    exact (sp ψ₀ m₀).span_eq_top hp ((k ψ₀ m₀).lin (hx ψ₀ m₀)) o

end

section
variable {S : Type} [NormedCommRing S] [NormedAlgebra (PadicAlgCl p) S] [NormOneClass S] [IsUltrametricDist S] [CompleteSpace S]
  {e : S →+* A}

variable (R e) in
def homZariskiNhds : Filter (S →+* R) where
  sets := {Z | ∃ h, IsUnit (e h) ∧ ∀ f : S →+* R, IsUnit (f h) → f ∈ Z}
  univ_sets := ⟨1, by simp⟩
  sets_of_superset := fun ⟨h, a, b⟩ s => ⟨h, a, fun f u => s (b f u)⟩
  inter_sets := fun ⟨h, a, b⟩ ⟨h', a', b'⟩ => ⟨h * h', by simp [a, a'], fun f u => by
    rw [map_mul, IsUnit.mul_iff] at u; exact ⟨b f u.1, b' f u.2⟩⟩

theorem eventually_zar_avoids {ι : Type} {η : Kˣ →ₜ* Sˣ} {δ} (sp : Spec e η δ) (l : IsLin p e) {P : ι → Prop} {κ : ι → Kˣ → PadicAlgCl p}
    (h : ∀ m, P m → Avoids δ (κ m)) (fin : {m | P m ∧ ¬ Avoids η (κ m)}.Finite) :
    ∀ᶠ f in homZariskiNhds R e, IsLin p f → ∀ δ', Spec f η δ' → ∀ m, P m → Avoids δ' (κ m) := by
  have this (m) (hm : P m ∧ ¬ Avoids η (κ m)) : ∀ᶠ f in homZariskiNhds R e, IsLin p f → ∀ δ', Spec f η δ' → Avoids δ' (κ m) := by
    obtain ⟨u, hu⟩ := avoids_iff.1 (h m hm.1)
    exact ⟨η u - algebraMap _ S (κ m u), by rwa [map_sub, sp.eq, l], fun f hu l δ' sp => .of_isUnit (u := u) (by rwa [map_sub, sp.eq, l] at hu)⟩
  filter_upwards [fin.eventually_all.2 this] with f k l δ' sp m hm
  by_cases a : Avoids η (κ m)
  exacts [a.map sp l, k m ⟨hm, a⟩ l δ' sp]

theorem spec_prod {η : Fin N → Kˣ →ₜ* Sˣ} {δ : Fin N → _} (sp : ∀ i, Spec e (η i) (δ i)) {k : Fin N → ℕ} (ne : k ≠ 0) :
    Spec e (∏ i, η i ^ k i) (∏ i, δ i ^ k i) := by
  obtain ⟨i, -⟩ := Function.ne_iff.1 ne
  let f : (Kˣ →ₜ* Sˣ) →* Kˣ →ₜ* Aˣ := .mk' (push e (sp i).hom.cont) fun _ _ => ContinuousMonoidHom.ext fun _ => Units.ext (map_mul e _ _)
  have this (j) : δ j = f (η j) := ContinuousMonoidHom.ext fun u => Units.ext ((sp j).eq u).symm
  simp only [this, ← map_pow, ← map_prod]
  exact (sp i).hom.spec _

variable (R) in
theorem eventually_zar_good {η : Fin N → Kˣ →ₜ* Sˣ} {δ : Fin N → _} (sp : ∀ i, Spec e (η i) (δ i)) (l : IsLin p e) (g : Multivectors.Good δ) :
    ∀ᶠ f in homZariskiNhds R e, IsLin p f → ∀ δ' : Fin N → _, (∀ i, Spec f (η i) (δ' i)) → Multivectors.Good δ' := by
  have two {η : Kˣ →ₜ* Sˣ} {δ} (sp : Spec e η δ) (o : AvoidsH2Collisions δ) := eventually_zar_avoids (R := R) sp l o ((finite_collisions η).subset fun _ => .inr)
  filter_upwards [eventually_all.2 fun i => eventually_zar_avoids (R := R) (sp i) l (g.1 i).1 ((finite_collisions _).subset fun _ => .inl),
    eventually_all.2 fun i => two (sp i) (g.1 i).2,
    ((Set.finite_Iic fun _ : Fin N => (_ : ℕ)).inter_of_left {k | k ≠ 0}).eventually_all.2 fun k h => two (spec_prod sp h.2) (g.2 k h.2 h.1)]
    with f a b c l δ' sp
  exact ⟨fun i => ⟨a i l _ (sp i), b i l _ (sp i)⟩, fun k ne le => c k ⟨le, ne⟩ l _ (spec_prod sp ne)⟩

end

theorem To.exists_good (h : To U Ψ x) {β : Fin N → Kˣ →ₜ* Rˣ} {δ : Fin N → Kˣ →ₜ* Aˣ} (t : ∀ i, IsTw Ψ (β i) (δ i)) (g : Multivectors.Good δ) :
    ∃ (f : Chars Kˣ ℂ_[p] → ℂ_[p]) (c : C), Approx U f ∧ IsScalarLimit (fun ρ => f (x ρ)) c ∧ c ≠ 0 ∧
      ∀ ψ ∈ U, f ψ ≠ 0 → Multivectors.Good fun i => twist (β i) (.id _) ψ := by
  obtain ⟨S⟩ := Fn.nonempty p R h.aff.unif ⟨_, h.mem.exists.choose_spec⟩
  choose η u using fun i => S.exists_is (isFam_twist h.aff (β i) (.id _))
  obtain ⟨e, k⟩ := h.exists_ev A S
  obtain ⟨r, un, z⟩ := eventually_zar_good R (fun i => k.spec h (u i) (t i)) (k.lin h) g
  obtain ⟨res, n, nil⟩ := AnalyticCoordinates.exists_res ℂ_[p] R
  have a : Approx U fun ψ => res (S.ev ψ r) := ((S.hol r).map (LinearMap.toContinuousLinearMap res.toLinearMap)).approx
  obtain ⟨c, l⟩ := h.scalar a
  refine ⟨_, c, a, l x h, fun c0 => (un.neg.pow n).ne_zero ?_, fun ψ m ne => z (S.ev ψ) ?_ (S.lin ψ) _ fun i => u i ψ m⟩
  · have := ((((l x h).lim A).sub (k x h r)).pow n).eq (.const 0) (.of_forall fun _ => by
      rw [IsScalarTower.algebraMap_apply ℂ_[p] R A, ← map_sub, ← map_pow, nil, map_zero])
    rwa [c0, map_zero, zero_sub] at this
  · simpa using (IsNilpotent.neg ⟨n, nil (S.ev ψ r)⟩).isUnit_add_left_of_commute (ne.isUnit.map (algebraMap ℂ_[p] R)) (.all _ _)

end ArtinSoluble.L.Multivectors.MultivectorExtension
