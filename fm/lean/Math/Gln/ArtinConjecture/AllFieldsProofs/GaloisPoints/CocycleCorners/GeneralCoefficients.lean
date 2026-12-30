import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.CocycleCorners.TrivialAction

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.YCorner
open ArtinSoluble ArtinSoluble.CA ArtinSoluble.DiscreteCohomology ArtinAllFields ArtinAllFields.Gal IsLocalRing

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev}

theorem dec_conj_mem {w : Place p} {x : F.G} (hx : ↑x ∈ w.D) :
    (⟨F.mover w, F.mover_mem w⟩ : F.G) * x * (⟨F.mover w, F.mover_mem w⟩ : F.G)⁻¹ ∈ Dec (F.prime w) := by
  show F.mover w * (x : 𝔾 p) * (F.mover w)⁻¹ ∈ (F.prime w).place.D
  rw [← F.mover_smul]
  exact Place.conj_mem_D_smul.2 hx

theorem discrete_cochain (hF : F.F1) (hS : S.L1) {Y : Type} [AddCommGroup Y] {n : ℕ} (hn : ∀ y : Y, p ^ n • y = 0)
    (f : F.G → F.G → Y) (hc : IsLocallyConstant (Function.uncurry f))
    (h2 : ∀ g h l, f g h + f (g * h) l = f h l + f g (h * l))
    (hu : ∀ g, ∀ h ∈ inertiaOff F.G S.set, f g h = 0 ∧ f h g = 0)
    (hl : ∀ v ∈ S.primes, ∃ e : Dec v → Y, IsLocallyConstant e ∧ ∀ g h : Dec v, e (g * h) = e g + e h + f g h) :
    ∃ e : F.G → Y, IsLocallyConstant e ∧ (∀ g ∈ inertiaOff F.G S.set, e g = 0) ∧
      ∀ g h, e (g * h) = e g + e h + f g h := by
  classical
  choose e he he' using hl
  have : CompactSpace F.G := by infer_instance
  let R : Set Y := Set.range (Function.uncurry f) ∪ ⋃ v : S.primes, Set.range (e v.1 v.2)
  have hR : R.Finite := hc.range_finite.union (Set.finite_iUnion fun v => by
    have : CompactSpace (Dec v.1) := isCompact_iff_compactSpace.1
      (((Place.isClosed_D v.1.place).preimage continuous_subtype_val).isCompact)
    exact (he v.1 v.2).range_finite)
  let M : AddSubgroup Y := AddSubgroup.closure R
  have : AddGroup.FG M := (AddGroup.fg_iff_addSubgroup_fg M).2 ⟨hR.toFinset, by simp [M]⟩
  have : Finite M := AddCommGroup.finite_of_fg_torsion M fun x =>
    isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨p ^ n, pow_pos (Fact.out : p.Prime).pos n, Subtype.ext (hn x)⟩
  have mf : ∀ a b, f a b ∈ M := fun a b => AddSubgroup.subset_closure (Or.inl ⟨(a, b), rfl⟩)
  have me : ∀ v hv g, e v hv g ∈ M := fun v hv g => AddSubgroup.subset_closure
    (Or.inr (Set.mem_iUnion.2 ⟨⟨v, hv⟩, g, rfl⟩))
  obtain ⟨u, hu1, hu2, hu3⟩ := finite_cochain hF hS (M := M) (n := n) (fun m => Subtype.ext (hn m))
    (fun a b => ⟨f a b, mf a b⟩) (hc.desc _ Subtype.val Subtype.coe_injective)
    (fun g h l => Subtype.ext (h2 g h l)) (fun g h hh => ⟨Subtype.ext (hu g h hh).1, Subtype.ext (hu g h hh).2⟩)
    fun w hw => by
      let m : F.G := ⟨F.mover w, F.mover_mem w⟩
      have hv : F.prime w ∈ S.primes := by
        rw [S.mem_primes, ← F.mover_smul]
        exact S.isLevel.stable _ m.2 _ hw
      let j : ↥(w.D ⊓ F.G) → F.G := fun x => ⟨x.1, x.2.2⟩
      let e0 : F.G → Y := fun x => if hx : ↑x ∈ w.D then e _ hv ⟨_, dec_conj_mem hx⟩ + f m⁻¹ (m * x * m⁻¹) - f x m⁻¹ else 0
      have mem : ∀ x, e0 x ∈ M := fun x => by
        unfold e0
        split
        · exact sub_mem (add_mem (me _ _ _) (mf _ _)) (mf _ _)
        · exact zero_mem _
      refine ⟨fun x => ⟨e0 x, mem x⟩, ?_, fun a b ha hb => Subtype.ext ?_⟩
      · have lc : IsLocallyConstant fun x : ↥(w.D ⊓ F.G) => e0 (j x) := by
          have eq : (fun x : ↥(w.D ⊓ F.G) => e0 (j x)) = fun x =>
              e _ hv ⟨_, dec_conj_mem (x := j x) x.2.1⟩ + f m⁻¹ (m * j x * m⁻¹) - f (j x) m⁻¹ :=
            funext fun x => dif_pos x.2.1
          have cj : Continuous j := by fun_prop
          rw [eq]
          exact (((he _ hv).comp_continuous (by fun_prop)).comp₂
            (hc.comp_continuous (f := fun x => (m⁻¹, m * j x * m⁻¹)) (by fun_prop)) (· + ·)).comp₂
            (hc.comp_continuous (f := fun x => (j x, m⁻¹)) (by fun_prop)) (· - ·)
        have : CompactSpace ↥(w.D ⊓ F.G) := inferInstanceAs (CompactSpace (Tate.Loc F.K w))
        obtain ⟨U, hU⟩ := Selmer.uniform_right (T := Unit) (lc.comp_continuous continuous_fst)
        exact ⟨U, fun a u ha hu hU' => Subtype.ext (hU ⟨u, hu, u.2⟩ hU' ⟨a, ha, a.2⟩ ())⟩
      · have hab : ↑(a * b) ∈ w.D := mul_mem ha hb
        change e0 (a * b) = e0 a + e0 b + f a b
        simp only [e0, dif_pos ha, dif_pos hb, dif_pos hab]
        have E1 := he' _ hv ⟨_, dec_conj_mem ha⟩ ⟨_, dec_conj_mem hb⟩
        have E2 : (⟨_, dec_conj_mem hab⟩ : Dec (F.prime w)) = ⟨_, dec_conj_mem ha⟩ * ⟨_, dec_conj_mem hb⟩ :=
          Subtype.ext (show m * (a * b) * m⁻¹ = m * a * m⁻¹ * (m * b * m⁻¹) by group)
        rw [E2, E1, show m * (a * b) * m⁻¹ = m * a * m⁻¹ * (m * b * m⁻¹) by group]
        have A1 := h2 m⁻¹ (m * a * m⁻¹) (m * b * m⁻¹)
        have A2 := h2 a m⁻¹ (m * b * m⁻¹)
        have A3 := h2 a b m⁻¹
        rw [show m⁻¹ * (m * a * m⁻¹) = a * m⁻¹ by group] at A1
        rw [show m⁻¹ * (m * b * m⁻¹) = b * m⁻¹ by group] at A2
        linear_combination (norm := (dsimp; abel)) -A1 + A2 - A3
  exact ⟨fun g => u g, hu1.comp _, fun g hg => by simp [hu2 g hg], fun g h => congrArg Subtype.val (hu3 g h)⟩

variable {A : Type} [CommRing A] [IsCNL A]

theorem artinian_quot {M : Type} [AddCommGroup M] [Module A M] [Module.Finite A M] (k : ℕ) :
    IsArtinian A (M ⧸ Model.fil A M k) := by
  rw [Model.fil]
  cases k with
  | zero =>
    have : Subsingleton (M ⧸ (Ring.jacobson A ^ 0 • ⊤ : Submodule A M)) := by
      rw [Submodule.Quotient.subsingleton_iff]; simp
    infer_instance
  | succ k =>
    let I := Ring.jacobson A ^ (k + 1)
    have hI : I ≤ maximalIdeal A := by
      rw [← ringJacobson_eq_maximalIdeal]; exact Ideal.pow_le_self k.succ_ne_zero
    have : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.2 fun e => (maximalIdeal.isMaximal A).ne_top (top_le_iff.1 (e ▸ hI))
    have : IsLocalRing (A ⧸ I) := IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    have hn : IsNilpotent (maximalIdeal (A ⧸ I)) := ⟨k + 1, by
      rw [← IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective, ← Ideal.map_pow,
        Submodule.zero_eq_bot, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker, ← ringJacobson_eq_maximalIdeal]⟩
    have : IsArtinianRing (A ⧸ I) := (isArtinianRing_iff_isNilpotent_maximalIdeal _).2 hn
    have : Module.Finite (A ⧸ I) (M ⧸ (I • ⊤ : Submodule A M)) := Module.Finite.of_restrictScalars_finite A _ _
    exact isArtinian_of_surjective_algebraMap (R := A ⧸ I) Ideal.Quotient.mk_surjective

theorem exists_coset {M : Type} [AddCommGroup M] [Module A M] [Module.Finite A M] (W : ℕ → Submodule A M) (hW : Antitone W)
    (hfil : ∀ n, Model.fil A M n ≤ W n) (a : ℕ → M) (ha : ∀ n m, n ≤ m → a m - a n ∈ W n) : ∃ x, ∀ n, x - a n ∈ W n := by
  have st : ∀ k, ∃ N, ∀ m, N ≤ m → W m ⊔ Model.fil A M k = W N ⊔ Model.fil A M k := by
    intro k
    have := artinian_quot (A := A) (M := M) k
    obtain ⟨N, hN⟩ := monotone_stabilizes_iff_artinian.2 this
      ⟨fun m => OrderDual.toDual ((W m).map (Model.fil A M k).mkQ), fun a b h => Submodule.map_mono (hW h)⟩
    refine ⟨N, fun m hm => ?_⟩
    have e : (W N).map (Model.fil A M k).mkQ = (W m).map (Model.fil A M k).mkQ := hN m hm
    simpa [Submodule.comap_map_eq, sup_comm] using congrArg (Submodule.comap (Model.fil A M k).mkQ) e.symm
  choose N0 hN0 using st
  let N : ℕ → ℕ := fun k => k + ∑ i ∈ Finset.range (k + 1), N0 i
  have hN : ∀ k, N0 k ≤ N k := fun k => le_add_left (Finset.single_le_sum (fun i _ => Nat.zero_le (N0 i)) (by simp))
  have hk : ∀ k, k ≤ N k := fun k => Nat.le_add_right _ _
  have mono : Monotone N := fun a b h => Nat.add_le_add h (Finset.sum_le_sum_of_subset (by
    intro i hi; simp at hi ⊢; omega))
  have step : ∀ k, ∀ y : {y : M // y - a (N k) ∈ W (N k)},
      ∃ z : {z : M // z - a (N (k + 1)) ∈ W (N (k + 1))}, z.1 - y.1 ∈ Model.fil A M k := by
    intro k y
    have hle : N k ≤ N (k + 1) := mono k.le_succ
    have h1 : y.1 - a (N (k + 1)) ∈ W (N (k + 1)) ⊔ Model.fil A M k := by
      rw [hN0 k _ ((hN k).trans hle), ← hN0 k _ (hN k)]
      refine Submodule.mem_sup_left ?_
      simpa using sub_mem y.2 (ha _ _ hle)
    obtain ⟨z, hz, z', hz', e⟩ := Submodule.mem_sup.1 h1
    exact ⟨⟨z + a (N (k + 1)), by simpa using hz⟩, by
      rw [show z + a (N (k + 1)) - y.1 = -z' by linear_combination (norm := abel) e]; exact neg_mem hz'⟩
  choose g hg using step
  let y : ∀ k, {y : M // y - a (N k) ∈ W (N k)} := fun k => Nat.rec ⟨a (N 0), by simp⟩ g k
  have hy : ∀ m n, m ≤ n → (y m).1 - (y n).1 ∈ Model.fil A M m := by
    intro m n h
    induction n, h using Nat.le_induction with
    | base => simp
    | succ n h ih =>
      have : (y (n + 1)).1 - (y n).1 ∈ Model.fil A M m := Model.fil_anti h (hg n (y n))
      simpa using sub_mem ih this
  obtain ⟨x, hx⟩ := Model.fil_complete (fun k => (y k).1) hy
  refine ⟨x, fun n => ?_⟩
  have := add_mem (add_mem (neg_mem (hfil n (hx n))) (hfil n (hy n n le_rfl))) (hW (hk n) (y n).2)
  have h3 := add_mem this (ha n (N n) (hk n))
  convert h3 using 1
  abel

variable (S) in
def homs' (Y : Type) [AddCommGroup Y] [Module A Y] : Submodule A (F.G → Y) where
  carrier := {d | (∀ a b, d (a * b) = d a + d b) ∧ IsLocallyConstant d ∧ ∀ g ∈ inertiaOff F.G S.set, d g = 0}
  zero_mem' := ⟨by simp, .const 0, by simp⟩
  add_mem' a b := ⟨fun g h => by simp only [Pi.add_apply, a.1, b.1]; abel, a.2.1.comp₂ b.2.1 (· + ·),
    fun g h => by simp [a.2.2 g h, b.2.2 g h]⟩
  smul_mem' c _ a := ⟨fun g h => by simp [a.1, smul_add], a.2.1.comp (c • ·), fun g h => by simp [a.2.2 g h]⟩

variable (S) in
theorem exists_gens : ∃ B : Finset F.G, ∀ (Y : Type) [AddCommGroup Y] (d : F.G → Y), (∀ a b, d (a * b) = d a + d b) →
    IsLocallyConstant d → ∀ (N : ℕ), (∀ y : Y, p ^ N • y = 0) → (∀ g ∈ inertiaOff F.G S.set, d g = 0) →
    (∀ b ∈ B, d b = 0) → ∀ g, d g = 0 := by
  classical
  obtain ⟨s, hs⟩ := Cl.fg S.isLevel.1
  refine ⟨s.image S.out, fun Y _ d hd hlc N hN hu hB => ?_⟩
  have hcl := hom_clKer hd hlc hN hu
  let φ : F.G →* Multiplicative Y := MonoidHom.mk' (fun g => Multiplicative.ofAdd (d g))
    fun a b => by rw [hd]; rfl
  let P : Subgroup S.LevelClassGroup := φ.ker.map (QuotientGroup.mk' (clKer F.G S.set))
  have ho : IsOpen (P : Set S.LevelClassGroup) :=
    QuotientGroup.isOpenMap_coe _ (hlc.isOpen_fiber 0)
  have hP : P = ⊤ := by
    have := Subgroup.topologicalClosure_minimal (Subgroup.closure (s : Set S.LevelClassGroup)) (t := P) ((Subgroup.closure_le _).2 ?_)
      (Subgroup.isClosed_of_isOpen _ ho)
    · rw [hs] at this
      exact top_le_iff.1 this
    intro x hx
    exact ⟨S.out x, hB _ (Finset.mem_image_of_mem _ hx), Function.surjInv_eq (toCl_surjective _ _) x⟩
  intro g
  obtain ⟨k, hk, e⟩ : (QuotientGroup.mk' (clKer F.G S.set)) g ∈ P := hP ▸ Subgroup.mem_top _
  have hk' : d k = 0 := hk
  have := hd k (k⁻¹ * g)
  rwa [mul_inv_cancel_left, hk', hcl _ (QuotientGroup.eq.1 e), add_zero] at this

theorem limit_cochain (hF : F.F1) (hS : S.L1) (hp : (p : A) ∈ nonunits A) {N : Type} [AddCommGroup N] [Module A N]
    [Module.Finite A N] (f : F.G → F.G → N) (hc : IsCont A (Function.uncurry f))
    (h2 : ∀ g h l, f g h + f (g * h) l = f h l + f g (h * l))
    (hu : ∀ g, ∀ h ∈ inertiaOff F.G S.set, f g h = 0 ∧ f h g = 0)
    (hl : ∀ v ∈ S.primes, ∃ e : Dec v → N, IsCont A e ∧ ∀ g h : Dec v, e (g * h) = e g + e h + f g h) :
    ∃ e : F.G → N, IsCont A e ∧ (∀ g ∈ inertiaOff F.G S.set, e g = 0) ∧ ∀ g h, e (g * h) = e g + e h + f g h := by
  classical
  obtain ⟨B, hB⟩ := exists_gens S
  have hp' : (p : A) ∈ maximalIdeal A := hp
  let q := fun n => (Model.fil A N n).mkQ
  have kq : ∀ n, ∀ r ∈ Ring.jacobson A ^ n, ∀ x : N ⧸ Model.fil A N n, r • x = 0 := fun n r hr x => by
    induction x using Submodule.Quotient.induction_on with
    | _ x => exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.smul_mem_smul hr trivial)
  have hn : ∀ n, ∀ y : N ⧸ Model.fil A N n, p ^ n • y = 0 := fun n y => by
    induction y using Submodule.Quotient.induction_on with
    | _ x => exact (Submodule.Quotient.mk_eq_zero _).2 (Model.pow_smul_mem_fil hp' n x)
  have sol : ∀ n, ∃ e : F.G → N ⧸ Model.fil A N n, IsLocallyConstant e ∧ (∀ g ∈ inertiaOff F.G S.set, e g = 0) ∧
      ∀ g h, e (g * h) = e g + e h + q n (f g h) := fun n =>
    discrete_cochain hF hS (hn n) (fun g h => q n (f g h)) ((hc.map (q n)).isLocallyConstant (kq n))
      (fun g h l => by simp only [← map_add, h2]) (fun g h hh => by simp [hu g h hh])
      fun v hv => (hl v hv).elim fun e he => ⟨fun g => q n (e g), (he.1.map (q n)).isLocallyConstant (kq n),
        fun g h => by simp only [he.2, map_add]⟩
  choose e1 elc eu eeq using sol
  let π : ∀ {m n : ℕ}, m ≤ n → (N ⧸ Model.fil A N n) →ₗ[A] N ⧸ Model.fil A N m := fun h => Submodule.factor (Model.fil_anti h)
  have πq : ∀ {m n : ℕ} (h : m ≤ n) (x : N), π h (q n x) = q m x := fun h x => rfl
  have diff : ∀ {m n : ℕ} (h : m ≤ n), (fun g => π h (e1 n g) - e1 m g) ∈ homs' (A := A) S (N ⧸ Model.fil A N m) :=
    fun {m n} h => ⟨fun a b => by simp only [eeq, map_add, πq]; abel,
      ((elc n).comp _).comp₂ (elc m) (· - ·), fun g hg => by simp [eu n g hg, eu m g hg]⟩
  let res : ∀ n, (F.G → N ⧸ Model.fil A N n) →ₗ[A] B → N ⧸ Model.fil A N n := fun n =>
    LinearMap.funLeft A _ Subtype.val
  let qB : ∀ n, (B → N) →ₗ[A] B → N ⧸ Model.fil A N n := fun n => LinearMap.compLeft (q n) B
  let W : ℕ → Submodule A (B → N) := fun n => ((homs' S _).map (res n)).comap (qB n)
  have hW : Antitone W := by
    intro m n h x hx
    obtain ⟨d, hd, e⟩ := hx
    refine ⟨fun g => π h (d g), ⟨fun a b => by simp only [hd.1, map_add], hd.2.1.comp _, fun g hg => by simp [hd.2.2 g hg]⟩,
      funext fun b => ?_⟩
    exact congrArg (π h) (congrFun e b)
  have hfil : ∀ n, Model.fil A (B → N) n ≤ W n := fun n x hx => by
    refine ⟨0, zero_mem _, ?_⟩
    rw [map_zero]
    refine funext fun b => ((Submodule.Quotient.mk_eq_zero _).2 ?_).symm
    exact IsCont.map_mem_smul (LinearMap.proj b : (B → N) →ₗ[A] N) (fun _ _ => Submodule.mem_top) hx
  choose a ha using fun (n : ℕ) (b : B) => (q n : N →ₗ[A] _).range_eq_top.1 (Submodule.range_mkQ _) (e1 n b)
  obtain ⟨x, hx⟩ := exists_coset W hW hfil a fun m n h => ⟨_, diff h, funext fun b => by
    change π h (e1 n b) - e1 m b = q m (a n b - a m b)
    rw [map_sub, ← ha n b, ← ha m b, πq h]⟩
  choose d hd hd' using hx
  let e2 : ∀ n, F.G → N ⧸ Model.fil A N n := fun n g => e1 n g + d n g
  have e2B : ∀ n (b : B), e2 n b = q n (x b) := fun n b => by
    have : d n b = q n (x b - a n b) := congrFun (hd' n) b
    simp only [e2, this, map_sub, ha]; abel
  have coh : ∀ {m n : ℕ} (h : m ≤ n) (g : F.G), π h (e2 n g) = e2 m g := by
    intro m n h g
    refine sub_eq_zero.1 (hB _ (fun g => π h (e2 n g) - e2 m g) ?_ ?_ m (hn m) ?_ ?_ g)
    · intro a b
      simp only [e2, eeq, (hd n).1, (hd m).1, map_add, πq]; abel
    · exact (((elc n).comp₂ (hd n).2.1 (· + ·)).comp _).comp₂ ((elc m).comp₂ (hd m).2.1 (· + ·)) (· - ·)
    · intro g hg
      simp [e2, eu n g hg, eu m g hg, (hd n).2.2 g hg, (hd m).2.2 g hg]
    · intro b hb
      rw [show e2 n b = _ from e2B n ⟨b, hb⟩, show e2 m b = _ from e2B m ⟨b, hb⟩, πq h, sub_self]
  choose u hu' using fun (g : F.G) (n : ℕ) => (q n : N →ₗ[A] _).range_eq_top.1 (Submodule.range_mkQ _) (e2 n g)
  have hcomp : ∀ g, ∃ y, ∀ n, u g n - y ∈ Model.fil A N n := fun g => Model.fil_complete (u g) fun m n h =>
    (Submodule.Quotient.eq _).1 (by
      have := coh h g
      rw [← hu' g n, ← hu' g m, πq h] at this
      exact this.symm)
  choose e he using hcomp
  have hq : ∀ g n, q n (e g) = e2 n g := fun g n => by
    rw [← hu' g n, eq_comm]; exact (Submodule.Quotient.eq _).2 (he g n)
  refine ⟨e, isCont_iff_of_finite.2 fun n t => ?_, fun g hg => Model.fil_sep (A := A) fun n => ?_, fun g h => ?_⟩
  · filter_upwards [((elc n).comp₂ (hd n).2.1 (· + ·)).eventually_eq t] with s hs
    exact (Submodule.Quotient.eq _).1 ((hq s n).trans (hs.trans (hq t n).symm))
  · refine (Submodule.Quotient.mk_eq_zero _).1 ((hq g n).trans ?_)
    simp [e2, eu n g hg, (hd n).2.2 g hg]
  · refine sub_eq_zero.1 (Model.fil_sep (A := A) fun n => (Submodule.Quotient.mk_eq_zero _).1 ?_)
    change q n _ = 0
    simp only [map_sub, map_add, hq, e2, eeq, (hd n).1]; abel

theorem exists_cochain (hF : F.F1) (hS : S.L1) (hp : (p : A) ∈ nonunits A) {X : Type} [AddCommGroup X] [Module A X]
    (f : F.G → F.G → X) (hc : IsCont A (Function.uncurry f)) (h2 : ∀ g h l, f g h + f (g * h) l = f h l + f g (h * l))
    (hu : ∀ g, ∀ h ∈ inertiaOff F.G S.set, f g h = 0 ∧ f h g = 0)
    (hl : ∀ v ∈ S.primes, ∃ e : Dec v → X, IsCont A e ∧ ∀ g h : Dec v, e (g * h) = e g + e h + f g h) :
    ∃ e : F.G → X, IsCont A e ∧ (∀ g ∈ inertiaOff F.G S.set, e g = 0) ∧ ∀ g h, e (g * h) = e g + e h + f g h := by
  classical
  choose e he he' using hl
  let N : Submodule A X := Submodule.span A (Set.range (Function.uncurry f)) ⊔
    ⨆ v : S.primes, Submodule.span A (Set.range (e v.1 v.2))
  have : Module.Finite A N := Module.Finite.iff_fg.2 (hc.fg_span.sup (Submodule.fg_iSup _ fun v => (he _ v.2).fg_span))
  have mf : ∀ a b, f a b ∈ N := fun a b => Submodule.mem_sup_left (Submodule.subset_span ⟨(a, b), rfl⟩)
  have me : ∀ v hv g, e v hv g ∈ N := fun v hv g => Submodule.mem_sup_right
    (Submodule.mem_iSup_of_mem (⟨v, hv⟩ : S.primes) (Submodule.subset_span ⟨g, rfl⟩))
  obtain ⟨u, h1, h2', h3⟩ := limit_cochain hF hS hp (fun a b => (⟨f a b, mf a b⟩ : N))
    (IsCont.of_injective N.subtype N.injective_subtype hc) (fun g h l => Subtype.ext (h2 g h l))
    (fun g h hh => ⟨Subtype.ext (hu g h hh).1, Subtype.ext (hu g h hh).2⟩)
    fun v hv => ⟨fun g => ⟨e v hv g, me v hv g⟩, IsCont.of_injective N.subtype N.injective_subtype (he v hv),
      fun g h => Subtype.ext (he' v hv g h)⟩
  exact ⟨fun g => u g, h1.map N.subtype, fun g hg => by simp [h2' g hg], fun g h => congrArg Subtype.val (h3 g h)⟩

end ArtinAllFieldsProofs.YCorner
