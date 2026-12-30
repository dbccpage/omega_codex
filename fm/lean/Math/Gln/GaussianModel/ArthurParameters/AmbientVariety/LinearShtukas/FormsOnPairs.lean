import Gln.GaussianModel.ArthurParameters.AmbientVariety.LinearShtukas.RestrictionOfScalars
import Gln.GaussianModel.ArthurParameters.AmbientVariety.Defs

noncomputable section

namespace ArthurParameters.Ground

open RamanujanBound RamanujanBound.Witt Ambient Matrix
open scoped MatrixGroups DualNumber

variable {𝔊 : Ground} {n R S : Type} [Fintype n] [DecidableEq n] [CommRing R] [Algebra 𝔊.k R] [CommRing S] [Algebra 𝔊.k S] {w j : ℕ} {J : Ideal R}
  {J' : Ideal S} {Γ : Subgroup SL(𝔊.N n, 𝔊.F₀.K)}

variable (𝔊 n R w) in
abbrev shift : 𝔊.Big n (𝔊.W R) := toW (𝔊.diag R fun _ => w)

theorem dvd_shift {M} (h : M ∣ 𝔊.shift n R w) (f : 𝔊.Hom R S) : M.map f.witt ∣ 𝔊.shift n S w := by simpa [map_toW] using map_dvd f.witt.mapMatrix h

theorem exists_shift (le : w ≤ 𝔊.r) : ∃ P P' : 𝔊.Big n 𝔊.F₀.O, P * P' = 𝔊.F₀.ϖ • 1 ∧ P.det ∣ 𝔊.F₀.ϖ ^ (w * Fintype.card n) ∧
    P.map (algebraMap _ _) = 𝔊.shift n R w := by
  obtain ⟨c, e⟩ := (pow_dvd_pow _ le).trans 𝔊.ramified.associated.dvd
  have := 𝔊.ramified.associated.map (Algebra.norm 𝔊.F₀.O)
  rw [map_pow, Algebra.norm_algebraMap_of_basis 𝔊.ramified.basis, Fintype.card_fin, Associated.pow_iff (NeZero.ne 𝔊.r)] at this
  refine ⟨flat 𝔊.ramified.basis (𝔊.F.ϖ ^ w • 1), flat 𝔊.ramified.basis (c • 1), ?_, ?_, ?_⟩
  · rw [← map_mul, smul_mul_smul_comm, ← e, algebraMap_smul]; simp
  · simpa [det_flat, ← pow_mul] using this.pow_pow.dvd
  · simp [toW_const, smul_one_eq_diagonal, shift, diag]

theorem shift_dvd (le : w ≤ 𝔊.r) : 𝔊.shift n R w ∣ ϖ (𝔊.ι R) • 1 := by
  obtain ⟨P, P', e, -, h⟩ := exists_shift (n := n) (R := R) le
  exact ⟨P'.map (algebraMap _ _), by rw [← h, ← Matrix.map_mul, e]; simp [smul_one_eq_diagonal]⟩

theorem Hom.tiny (f : 𝔊.Hom R S) (l : J ≤ J'.comap f.toRingHom) {M : 𝔊.Big n (𝔊.W R)} (t : Tiny J M) : Tiny J' (M.map f.witt) :=
  fun i j => Witt.mem_ideal.2 fun k => l (Witt.mem_ideal.1 (t i j) k)

theorem Hom.map_σ (f : 𝔊.Hom R S) (M : 𝔊.Big n (𝔊.W R)) : (M.map Witt.σ).map f.witt = (M.map f.witt).map Witt.σ := by ext; simp

variable (𝔊 n w j J) in
structure Pair where
  (left right : Inclusion (Fin (𝔊.N n)) (𝔊.ι R))
  left_length : left.length = j
  right_length : right.length = j
  left_dvd : left.b ∣ 𝔊.shift n R w
  right_dvd : right.b ∣ 𝔊.shift n R w
  γ : GL (Fin (𝔊.N n)) 𝔊.F₀.K
  G : 𝔊.Big n (𝔊.W R)
  index : ℕ
  frob : Tiny J ((G * left.b).map Witt.σ - G * right.b)
  det : Associated (ϖ _ ^ index) G.det
  near : G * left.b ∣ 𝔊.shift n R w

variable (Γ J) in
def Agree (γ γ' : GL (Fin (𝔊.N n)) 𝔊.F₀.K) (G G' U : 𝔊.Big n (𝔊.W R)) : Prop := ∃ δ ∈ Γ, ∃ (l : ℕ) (C : 𝔊.Big n 𝔊.F₀.O),
  γ'.1 * C.map (algebraMap _ 𝔊.F₀.K) = 𝔊.F₀.ϖ ^ l • (δ.1 * γ.1) ∧ Tiny J.radical (C.map (algebraMap _ (𝔊.W R)) * G - 𝔊.F₀.ϖ ^ l • (G' * U))

theorem Agree.refl (γ) (G : 𝔊.Big n (𝔊.W R)) : Agree J Γ γ γ G G 1 := ⟨1, Γ.one_mem, 0, 1, by simp [Tiny]⟩

theorem Agree.map {γ γ' G G' U} (f : 𝔊.Hom R S) (l : J ≤ J'.comap f.toRingHom) :
    Agree J Γ γ γ' G G' U → Agree J' Γ γ γ' (G.map f.witt) (G'.map f.witt) (U.map f.witt) := fun ⟨δ, m, i, C, e, t⟩ => ⟨δ, m, i, C, e, by
  simpa [Matrix.map_sub, Matrix.map_mul, Matrix.map_smul, Function.comp_def] using f.tiny ((Ideal.radical_mono l).trans (J'.comap_radical _).ge) t⟩

@[simps] def Pair.map (f : 𝔊.Hom R S) (l : J ≤ J'.comap f.toRingHom) (x : 𝔊.Pair n w j J) : 𝔊.Pair n w j J' where
  left := x.left.map f.toRingHom f.comm
  right := x.right.map f.toRingHom f.comm
  left_length := x.left_length
  right_length := x.right_length
  left_dvd := dvd_shift x.left_dvd f
  right_dvd := dvd_shift x.right_dvd f
  γ := x.γ
  G := x.G.map f.witt
  index := x.index
  frob := by simpa only [Matrix.map_sub _ (map_sub _), Matrix.map_mul, f.map_σ] using f.tiny l x.frob
  det := by simpa [AlgHom.map_det] using x.det.map f.witt
  near := Matrix.map_mul.symm.dvd.trans (dvd_shift x.near f)

variable (w j Γ) in
structure Embedding where
  T : Finset (Fin (𝔊.N n))
  card : T.card = j
  deep (p) : idx p ∈ T → w ≤ p.2.1
  le : w ≤ 𝔊.r
  Φ : Forms (w * Fintype.card n) T 𝔊.k Γ

variable (n w) in
theorem eventually_embedding [HasForms] (pos : 0 < j) (le : j ≤ w * Fintype.card n) : ∀ᶠ r in Filter.atTop, ∀ (𝔊 : Ground) [Formal.IsLocallyFinite 𝔊.k 𝔊.p]
    (Γ : Subgroup SL(𝔊.N n, 𝔊.F₀.K)) [IsSmallLattice Γ], 𝔊.r = r → 4 ≤ 𝔊.F₀.f → Nonempty (Embedding w j Γ) := by
  have p : 0 < Fintype.card n := Nat.pos_of_mul_pos_left (pos.trans_le le)
  obtain ⟨a⟩ := Fintype.card_pos_iff.1 p
  filter_upwards [(Filter.tendsto_id.const_mul_atTop' p).eventually (HasForms.out (w * Fintype.card n)), Filter.eventually_ge_atTop (w + j)]
  rintro _ h l 𝔊 _ Γ _ rfl f
  let e : Fin j ↪ Fin (𝔊.N n) := ⟨fun i => idx (a, ⟨w + i, by omega⟩), fun _ _ e => by simpa [Fin.ext_iff] using idx.injective e⟩
  have c : (Finset.univ.map e).card = j := by simp
  exact (@h 𝔊.F₀ 𝔊.k _ _ _ _ _ Γ ‹_› f (Finset.card_pos.1 (pos.trans_eq c.symm)) (c.trans_le le)).map fun Φ => ⟨_, c, fun p m => by
    obtain ⟨i, -, h⟩ := Finset.mem_map.1 m; obtain rfl := idx.injective h; simp, by omega, Φ⟩

namespace Embedding

variable (E : Embedding w j Γ) (x : 𝔊.Pair n w j J)

theorem splits {x : Inclusion _ (𝔊.ι R)} (l : x.length = j) (d : x.b ∣ 𝔊.shift n R w) : ∃ A A', x.Splits E.T A A' := by
  obtain ⟨c, e⟩ := d.trans (shift_dvd E.le)
  obtain ⟨Y, h⟩ := d
  obtain ⟨Z, k⟩ := exists_deep (𝔊 := 𝔊) (X := (1 : 𝔊.Big n R).submatrix id ((↑) : E.T → _)) (fun _ => w) fun p i l =>
    one_apply_ne fun e : idx p = i => l.not_ge (E.deep p (e ▸ i.2))
  exact Inclusion.exists_splits (E.card.trans l.symm) e.symm ⟨Y.map res * Z, by rwa [← Matrix.mul_assoc, ← Matrix.map_mul, ← h]⟩

structure Split where
  (A A' B B' : GL (Fin (𝔊.N n)) (𝔊.W R))
  left : x.left.Splits E.T A A'
  right : x.right.Splits E.T B B'

instance : Nonempty (E.Split x) :=
  let ⟨_, _, a⟩ := E.splits x.left_length x.left_dvd; let ⟨_, _, b⟩ := E.splits x.right_length x.right_dvd; ⟨_, _, _, _, a, b⟩

variable {E x}

def Split.shtuka (s : E.Split x) : let _ := (𝔊.ι R).toAlgebra; Shtuka 𝔊.F₀ (w * Fintype.card n) E.T J :=
  letI := (𝔊.ι R).toAlgebra
  ⟨s.A, s.A', s.B, s.B', x.γ, x.G, x.index, by have := x.frob; rwa [← s.left.eq, ← s.right.eq] at this,
    let ⟨u, e⟩ := x.det; ⟨_, u.isUnit, (sub_eq_zero.2 e.symm).symm ▸ (Witt.ideal (𝔊.ι R) J).zero_mem⟩, by
    obtain ⟨P, P', e, d, h⟩ := exists_shift (n := n) (R := R) E.le
    obtain ⟨H, k⟩ := x.near
    rw [← h, ← s.left.eq] at k
    exact ⟨P, P', e, d, H, (congrArg (Tiny J) (sub_eq_zero.2 k.symm)).mpr fun _ _ => Ideal.zero_mem _⟩⟩

variable [IsAdicComplete J R] [IsAdicComplete J' S] {y : 𝔊.Pair n w j J} {U L : GL (Fin (𝔊.N n)) (𝔊.W R)} {u v : R}

def Split.val (s : E.Split x) : Fin E.Φ.count → R :=
  letI := (𝔊.ι R).toAlgebra; haveI : IsScalarTower 𝔊.F₀.𝔽 𝔊.k R := .of_algebraMap_eq' rfl; E.Φ.val s.shtuka

theorem Split.val_iso (s : E.Split x) (t : E.Split y) (l : x.left.Square U y.left L u) (r : x.right.Square U y.right (L.1.map Witt.σ) v)
    (a : Agree J Γ x.γ y.γ x.G y.G U) (i) : v ^ E.Φ.deg * s.val i = u ^ (𝔊.p ^ 2 * E.Φ.deg) * t.val i := by
  have key {a b : R} (e : a ^ 2 = b ^ 2) : a ^ E.Φ.deg = b ^ E.Φ.deg := by obtain ⟨d, h⟩ := E.Φ.even.two_dvd; rw [h, pow_mul, pow_mul, e]
  rw [pow_mul', ← key (l.minor s.left t.left), ← key (r.minor s.right t.right), ← pow_mul']
  have p := l.comm
  have q := r.comm
  rw [← s.left.eq, ← t.left.eq] at p
  rw [← s.right.eq, ← t.right.eq] at q
  let _ := (𝔊.ι R).toAlgebra; have : IsScalarTower 𝔊.F₀.𝔽 𝔊.k R := .of_algebraMap_eq' rfl
  exact E.Φ.val_iso (x := s.shtuka) (y := t.shtuka) ⟨L, U, p, q, a⟩ i

variable (E x)

@[irreducible] def val : Fin E.Φ.count → R := (Classical.arbitrary (E.Split x)).val

theorem val_eq (s : E.Split x) : E.val x = s.val := funext fun i => by
  simpa [val] using Split.val_iso (U := 1) (L := 1) (v := 1) (Classical.arbitrary _) s (.refl _) (by simpa using .refl _) (.refl ..) i

theorem val_map (a : R →ₐ[𝔊.k] S) (l : J ≤ J'.comap (Hom.of a).toRingHom) (i) : E.val (x.map (.of a) l) i = a (E.val x i) := by
  obtain ⟨s⟩ : Nonempty (E.Split x) := inferInstance
  rw [E.val_eq x s, E.val_eq (x.map (.of a) l) ⟨_, _, _, _, s.left.map _ _, s.right.map _ _⟩]
  let _ := (𝔊.ι R).toAlgebra; have : IsScalarTower 𝔊.F₀.𝔽 𝔊.k R := .of_algebraMap_eq' rfl
  let _ := (𝔊.ι S).toAlgebra; have : IsScalarTower 𝔊.F₀.𝔽 𝔊.k S := .of_algebraMap_eq' rfl
  exact E.Φ.val_map a ⟨l, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ i

variable {x} in
theorem val_iso (l : x.left.Square U y.left L u) (r : x.right.Square U y.right (L.1.map Witt.σ) v) (a : Agree J Γ x.γ y.γ x.G y.G U) (i) :
    v ^ E.Φ.deg * E.val x i = u ^ (𝔊.p ^ 2 * E.Φ.deg) * E.val y i := by rw [val, val]; exact Split.val_iso _ _ l r a i

theorem exists_shtuka (x : 𝔊.Pair n w j (⊥ : Ideal 𝔊.k)) :
    ∃ y : Shtuka 𝔊.F₀ (w * Fintype.card n) E.T (⊥ : Ideal 𝔊.k), E.Φ.val y = E.val x ∧ y.γ = x.γ ∧ y.index = x.index ∧ y.G ≍ x.G := by
  have {R : Type} [CommRing R] [Algebra 𝔊.k R] (A B : Algebra 𝔊.F₀.𝔽 R) (e : A = B) (s t) (x : @Shtuka 𝔊.F₀ _ (w * Fintype.card n) E.T R _ A ⊥) :
      ∃ y, @Forms.val _ _ _ _ _ _ _ _ E.Φ R _ B _ t ⊥ _ y = @Forms.val _ _ _ _ _ _ _ _ E.Φ R _ A _ s ⊥ _ x ∧ 
        y.γ = (letI := A; x.γ) ∧ y.index = (letI := A; x.index) ∧ y.G ≍ (letI := A; x.G) := by
    subst e; exact ⟨x, rfl, rfl, rfl, .rfl⟩
  rw [val]; exact this (𝔊.ι 𝔊.k).toAlgebra 𝔊.algebra (Algebra.algebra_ext _ _ fun _ => rfl) _ _ (Classical.arbitrary (E.Split x)).shtuka

theorem exists_ne (x : 𝔊.Pair n w j (⊥ : Ideal 𝔊.k)) : ∃ i, E.val x i ≠ 0 := let ⟨y, e, _⟩ := E.exists_shtuka x; e ▸ E.Φ.exists_ne y

theorem separates (x y : 𝔊.Pair n w j (⊥ : Ideal 𝔊.k)) (i : x.index = y.index) (d : x.γ.1.det = y.γ.1.det) (c : 𝔊.k) (h : E.val x = c • E.val y) :
    ∃ U, Agree ⊥ Γ x.γ y.γ x.G y.G U := by
  obtain ⟨X, v, γ, l, G⟩ := E.exists_shtuka x
  obtain ⟨Y, v', γ', l', G'⟩ := E.exists_shtuka y
  obtain ⟨I⟩ := E.Φ.separates X Y 1 c (by simp only [Shtuka.volume, γ, γ', l, l', i, d, one_smul]) (by rw [v, v', h])
  rw [← γ, ← γ', ← eq_of_heq (α := 𝔊.Big n (𝔊.W 𝔊.k)) G, ← eq_of_heq (α := 𝔊.Big n (𝔊.W 𝔊.k)) G']
  exact ⟨I.upper.1, I.agree⟩

theorem immersion (x : 𝔊.Pair n w j (.span {ε} : Ideal 𝔊.k[ε])) [IsAdicComplete (.span {ε} : Ideal 𝔊.k[ε]) 𝔊.k[ε]] (c : 𝔊.k)
    (h : ∀ i, (E.val x i).snd = c * (E.val x i).fst) : ∀ w, x.right.b.map (fun z => (res z).fst) *ᵥ w = 0 → x.right.b.map (fun z => (res z).snd) *ᵥ w = 0 := by
  obtain ⟨s⟩ : Nonempty (E.Split x) := inferInstance
  rw [E.val_eq x s] at h
  rw [← s.right.eq]
  have (A : Algebra 𝔊.F₀.𝔽 𝔊.k[ε]) (e : A = TrivSqZeroExt.algebra' ..) (t : @IsScalarTower 𝔊.F₀.𝔽 𝔊.k 𝔊.k[ε] _ _ A.toSMul)
      (x : Shtuka 𝔊.F₀ (w * Fintype.card n) E.T (.span {ε} : Ideal 𝔊.k[ε])) (h : ∀ i, (E.Φ.val x i).snd = c * (E.Φ.val x i).fst) (w) :
      (Ambient.incl E.T x.B x.B').map (fun z => (res z).fst) *ᵥ w = 0 → (Ambient.incl E.T x.B x.B').map (fun z => (res z).snd) *ᵥ w = 0 := by
    subst e; exact E.Φ.immersion x c h w
  exact this (𝔊.ι _).toAlgebra (Algebra.algebra_ext _ _ fun _ => rfl) _ s.shtuka h

end Embedding

end ArthurParameters.Ground
