import Gln.GaussianModel.ArthurParameters.AmbientVariety.LinearShtukas.LatticeModification
import Gln.GaussianModel.ArthurParameters.AmbientVariety.LinearShtukas.Resultant

noncomputable section

namespace ArthurParameters.Ambient.Poly

open MvPolynomial

variable {k V τ A B : Type} [Field k] [IsAlgClosed k] [Fintype V] [DecidableEq V] [Fintype τ] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] {D : ℕ}

def mix (o : V) (c : V → τ → k) (Q : MvPolynomial V A) (G : τ → MvPolynomial V A) (i : V) : MvPolynomial V A := if i = o then Q else ∑ t, c i t • G t

theorem Resultant.map_mix (Φ : Resultant k V D) (f : A →ₐ[k] B) (o) (c : V → τ → k) (Q G) :
    f (Φ.val (mix o c Q G)) = Φ.val (mix o c (Q.map f.toRingHom) fun t => (G t).map f.toRingHom) := by
  rw [Φ.map]; congr 1; ext1 i; simp only [mix]; split_ifs <;> simp [Algebra.smul_def]

theorem homog_mix (o) (c : V → τ → k) {Q} {G : τ → MvPolynomial V A} (q : IsHomogeneous Q D) (g : ∀ t, (G t).IsHomogeneous D) (i) :
    (mix o c Q G i).IsHomogeneous D := by
  rw [mix]; split_ifs; exacts [q, Submodule.sum_mem (homogeneousSubmodule V A D) fun t _ => Submodule.smul_of_tower_mem _ _ (g t)]

theorem Resultant.compose_mix (Φ : Resultant k V D) (o) (c : V → τ → k) {Q} {G : τ → MvPolynomial V A} (q : IsHomogeneous Q D) (g : ∀ t, (G t).IsHomogeneous D)
    {M : Matrix V V A} (one : M.det = 1) (a b : A) :
    Φ.val (mix o c (C a * Poly.compose M Q) fun t => C b * Poly.compose M (G t)) = (a * b ^ (Fintype.card V - 1)) ^ Φ.e * Φ.val (mix o c Q G) := by
  have : Nonempty V := ⟨o⟩
  rw [← Φ.compose (homog_mix o c q g) one]
  convert Φ.mul (fun i => if i = o then a else b) _ using 3
  · simp only [mix]; split_ifs <;> simp [Finset.mul_sum, AlgHom.map_smul_of_tower]
  · simp [Finset.prod_ite, Finset.filter_eq', Finset.filter_ne']

variable (τ) in
theorem Resultant.exists_finset (Φ : Resultant k V D) (o : V) : ∃ s : Finset (V → τ → k), ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra k K]
    (Q : MvPolynomial V K) (G : τ → MvPolynomial V K), Q.IsHomogeneous D → (∀ t, (G t).IsHomogeneous D) → Q ≠ 0 → ¬HasZero G →
      ∃ c ∈ s, Φ.val (mix o c Q G) ≠ 0 := by
  classical
  let P (t : Option τ) : MvPolynomial V (MvPolynomial (Option τ × Mon V D) k) := ∑ α : Mon V D, monomial α.1 (X (t, α))
  obtain ⟨t, sub, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := MvPolynomial (Option τ × Mon V D) k)
    ((fun c : V → τ → k => Φ.val (mix o c (P none) fun t => P (some t))) '' .univ)).1 (IsNoetherian.noetherian _)
  obtain ⟨s, -, rfl⟩ := Finset.subset_set_image_iff.1 sub
  refine ⟨s, fun K _ _ _ Q G q g ne no => ?_⟩
  obtain ⟨c, n⟩ := exists_combination (k := k) g no q ne o
  replace n := Φ.ne (homog_mix o c q g) n
  contrapose! n
  let f : MvPolynomial (Option τ × Mon V D) k →ₐ[k] K := aeval fun p => (p.1.elim Q G).coeff p.2.1
  have (c : V → τ → k) : f (Φ.val (mix o c (P none) fun t => P (some t))) = Φ.val (mix o c Q G) := by
    simp only [Φ.map_mix, P, map_sum, map_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, f, aeval_X, Option.elim, sum_monomial q, sum_monomial (g _)]
  rw [← this]
  refine e.trans_le (Submodule.span_le (p := RingHom.ker f) |>.2 ?_) (Submodule.subset_span ⟨c, trivial, rfl⟩)
  rw [Finset.coe_image]; exact Set.image_subset_iff.2 fun c m => (this c).trans (n c m)

end ArthurParameters.Ambient.Poly

namespace ArthurParameters.Ground.Linear

open RamanujanBound Ambient Matrix Ambient.Poly
open scoped MatrixGroups DualNumber

variable {𝔊 : Ground} {n R : Type} [Fintype n] [DecidableEq n] [CommRing R] [Algebra 𝔊.k R] {w D : ℕ} {J : Ideal R} [IsAdicComplete J R]
  {Γ : Subgroup SL(𝔊.N n, 𝔊.F₀.K)}

theorem top_mul (le : w ≤ 𝔊.r) (M M' : Matrix n n (𝔊.Δ R)) : top (M * M') (fun _ => w) = top M (fun _ => w) * top M' fun _ => w := by
  rw [top, map_mul, Matrix.map_mul, ← Matrix.mul_assoc, layers_mul_toW (fun _ => le) (diag_comm ..)]; simp only [top, Matrix.mul_assoc]

instance : IsAdicComplete (.span {ε} : Ideal 𝔊.k[ε]) 𝔊.k[ε] := complete_of_nil (l := 2) (by simp [Ideal.span_singleton_pow])

section
variable [Nontrivial (Top n w)] {E : Embedding (4 * w + D) (w * Fintype.card n + 1) Γ} (Λ : Interpolation 𝔊.k (Top n w) (degree E))
  (Φ : Resultant 𝔊.k (Top n w) (degree E)) (le : 𝔊.p ^ 2 ≤ 𝔊.q) (o : Fin (𝔊.N n)) (s : Top n w)

variable (c : Top n w → Fin E.Φ.count → 𝔊.k) (i : Fin E.Φ.count)

def result (x : 𝔊.Linear n w D J) : R := Φ.val (mix s c (compose (top x.B fun _ => w) (x.twist.twist.poly o i Λ)) (x.twist.poly o · Λ))

include le in
theorem result_map {S : Type} [CommRing S] [Algebra 𝔊.k S] {J' : Ideal S} [IsAdicComplete J' S] (a : R →ₐ[𝔊.k] S) (l : J ≤ J'.comap (Hom.of a).toRingHom)
    (x : 𝔊.Linear n w D J) : (x.map (.of a) l).result Λ Φ o s c i = a (x.result Λ Φ o s c i) := by
  have (x : 𝔊.Linear n w D J) : (x.map (.of a) l).twist = x.twist.map (.of a) l := by
    let f : 𝔊.Hom R S := ⟨a.toRingHom.comp (𝔊.frob R).toRingHom, fun c => (congrArg a ((𝔊.frob R).comm c)).trans ((Hom.of a).comm c)⟩
    have k : J ≤ J'.comap f.toRingHom := fun _ m => l (le_frob (𝔊 := 𝔊) m)
    exact (x.map_map _ _ _ _ f k (by ext; simp [f])).trans (x.map_map _ _ _ _ f k rfl).symm
  rw [result, result, Φ.map_mix, this, this, map_compose, ← poly_map Λ le a l, map_B, ← map_top]; simp only [poly_map Λ le a l, Hom.of_toRingHom, AlgHom.toRingHom_eq_coe]

include le in
theorem result_iso {x y : 𝔊.Linear n w D J} {U u} (I : x.Iso Γ y U u) :
    y.result Λ Φ o s c i = u ^ (𝔊.q * E.Φ.deg * (𝔊.q + (w * Fintype.card n - 1)) * Φ.e) * x.result Λ Φ o s c i := by
  have r : w ≤ 𝔊.r := by have := E.le; omega
  have twist {x y : 𝔊.Linear n w D J} {U u} (I : x.Iso Γ y U u) : x.twist.Iso Γ y.twist (U.map Δ.σ) (u ^ 𝔊.q) := frob_apply (𝔊 := 𝔊) u ▸ I.map (𝔊.frob R) le_frob
  have comm : top y.B (fun _ => w) * top (U.map Δ.σ).1 (fun _ => w) = top U.1 (fun _ => w) * top x.B fun _ => w := by
    rw [← top_mul r, ← top_mul r, top, top, map_mul, map_mul, ← x.eq, ← y.eq, I.square.comm]; rfl
  rw [result, poly_iso Λ le (twist (twist I)), funext fun t => poly_iso (o := o) (i := t) Λ le (twist I), map_mul, ← AlgHom.comp_apply, ← compose_mul, comm,
    compose_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq, AlgHom.comp_apply,
    Φ.compose_mix s c (homog_compose (homog_poly Λ) _) (fun _ => homog_poly Λ) I.det, ← result]
  exact congrArg (· * _) (by simp [mul_comm w]; ring)

def seshadri : Section w D (𝔊.q * E.Φ.deg * (𝔊.q + (w * Fintype.card n - 1)) * Φ.e) Γ :=
  ⟨fun x => x.result Λ Φ o s c i, fun a => result_map Λ Φ le o s c i a, fun I => result_iso Λ Φ le o s c i I⟩

include le in
theorem not_hasZero (x : 𝔊.Linear n w D J) {K : Type} [Field K] (f : R →+* K) (π : R →ₐ[𝔊.k] 𝔊.k) (l : J ⊔ RingHom.ker f ≤ RingHom.ker π) :
    ¬HasZero fun i => (x.poly o i Λ).map f := fun z => by
  have k : J ≤ .comap (Hom.of π).toRingHom ⊥ := le_sup_left.trans l
  obtain ⟨a, n, e⟩ := exists_eliminant (fun i => x.homog_poly (o := o) (i := i) Λ) π.toRingHom fun ⟨v, n, z⟩ => by
    obtain ⟨t, n⟩ := Function.ne_iff.1 n
    obtain ⟨g, h⟩ := exists_flag (v := v) o (by have := E.le; omega) (Ne.isUnit n)
    obtain ⟨i, n⟩ := E.exists_ne ((x.map _ k).move h)
    exact n ((Moved.eval Λ le ⟨g, h, rfl⟩).symm.trans (by rw [poly_map Λ le]; exact z i))
  exact n (l (Ideal.mem_sup_right (e K f z)))

end

variable (w D Γ) in
structure Hodge where
  ι : Type
  [fintype : Fintype ι]
  (c N : ℕ)
  pos : 0 < c
  le : c ≤ w * Fintype.card n * N
  room : 4 * w + D ≤ 𝔊.r
  f : ι → Section w D (2 * c) Γ
  exists_ne (x : 𝔊.Linear n w D (⊥ : Ideal 𝔊.k)) : ∃ i, (f i).val x ≠ 0
  separates (x y : 𝔊.Linear n w D (⊥ : Ideal 𝔊.k)) (c) : x.index = y.index → x.γ.1.det = y.γ.1.det → (∀ i, (f i).val x = c * (f i).val y) →
    ∃ U, Agree ⊥ Γ (toK x.γ) (toK y.γ) (toW x.G) (toW y.G) U
  immersion (x : 𝔊.Linear n w D (.span {ε} : Ideal 𝔊.k[ε])) (c) : (∀ i, ((f i).val x).snd = c * ((f i).val x).fst) →
    ∀ v, (toW x.B).map (·.res.fst) *ᵥ v = 0 → (toW x.B).map (·.res.snd) *ᵥ v = 0
  P : Set ι
  order {R : Type} [CommRing R] [Algebra 𝔊.k R] {J : Ideal R} [IsAdicComplete J R] (x : 𝔊.Linear n w D J) (I : Ideal R) :
    (∀ s t, top x.B (fun _ => w) s t ∈ I) → ∀ i ∈ P, (f i).val x ∈ I ^ N
  zeros {R : Type} [CommRing R] [Algebra 𝔊.k R] {J : Ideal R} [IsAdicComplete J R] (x : 𝔊.Linear n w D J) (I : Ideal R) [I.IsPrime]
    (π : R →ₐ[𝔊.k] 𝔊.k) : J ⊔ I ≤ RingHom.ker π → (∀ i ∈ P, (f i).val x ∈ I) → ∀ s t, top x.B (fun _ => w) s t ∈ I

attribute [instance] Hodge.fintype

theorem snd_eq {k : Type} [Field k] {a b : k[ε]} {c : k} (n : a.fst ≠ 0) (e : (a * b).snd = c * (a * b).fst) : b.snd = (c - a.snd / a.fst) * b.fst := by
  simp at e; field_simp; linear_combination e

theorem nonempty_hodge [Nonempty n] (two : 2 ≤ w) (four : 4 ≤ 𝔊.F₀.f) (B : Embedding (4 * w + D) (w * Fintype.card n) Γ)
    (E : Embedding (4 * w + D) (w * Fintype.card n + 1) Γ) : Nonempty (Hodge w D Γ) := by
  have large : 𝔊.p ^ 2 * 2 ≤ 𝔊.q := (Nat.mul_le_mul_left _ 𝔊.F₀.p_prime.two_le).trans ((Nat.pow_le_pow_right (i := 3) 𝔊.F₀.p_pos (by omega)).trans 𝔊.F₀.q_eq.ge)
  have le : 𝔊.p ^ 2 < 𝔊.q := (lt_mul_of_one_lt_right (pow_pos 𝔊.F₀.p_pos _) one_lt_two).trans_le large
  have q : 0 < 𝔊.q := le.pos
  have card : 2 ≤ w * Fintype.card n := two.trans (Nat.le_mul_of_pos_right _ Fintype.card_pos)
  have : Nontrivial (Top n w) := Fintype.one_lt_card_iff_nontrivial.1 (lt_of_lt_of_eq card (by simp [mul_comm]))
  obtain ⟨s⟩ : Nonempty (Top n w) := inferInstance
  have o : Fin (𝔊.N n) := idx (s.1, 0)
  have pos : 0 < degree E := mul_pos (mul_pos q (by omega)) E.Φ.deg_pos
  obtain ⟨Λ⟩ := nonempty_interpolation (k := 𝔊.k) (V := Top n w) pos
  obtain ⟨Φ⟩ := nonempty_resultant (k := 𝔊.k) 𝔊.p pos s
  obtain ⟨T, mem⟩ := Φ.exists_finset (Fin E.Φ.count) s
  obtain ⟨e, eq⟩ := Nat.exists_eq_add_one.2 (mul_pos (mul_pos (mul_pos q E.Φ.deg_pos) (Nat.add_pos_left q (w * Fintype.card n - 1))) Φ.pos)
  refine ⟨(Fin B.Φ.count × Fin B.Φ.count) ⊕ (T × Fin E.Φ.count), (e + 1) * B.Φ.deg, degree E * Φ.e * (2 * B.Φ.deg), mul_pos e.succ_pos B.Φ.deg_pos, ?_, E.le,
    Sum.elim (fun i => (basic B i.1).mul (basic B i.2) (2 * e + 1) 1 (by ring))
      fun i => let f := seshadri Λ Φ le.le o s i.1 i.2; f.mul f (2 * B.Φ.deg) 0 (by rw [eq]; ring),
    fun x => ?_, fun x y c a b h => ?_, fun x c h => ?_, .range .inr, ?_, ?_⟩
  · calc _ = 𝔊.q * E.Φ.deg * Φ.e * B.Φ.deg * (𝔊.q + (w * Fintype.card n - 1)) := by rw [← eq]; ring
      _ ≤ 𝔊.q * E.Φ.deg * Φ.e * B.Φ.deg * (w * Fintype.card n * (2 * (𝔊.q - 𝔊.p ^ 2))) := Nat.mul_le_mul_left _ <|
        le_trans (b := w * Fintype.card n * 𝔊.q) (by have := Nat.add_sub_one_le_mul (a := w * Fintype.card n) (by omega) q.ne'; omega) (Nat.mul_le_mul_left _ (by omega))
      _ = _ := by unfold degree; ring
  · obtain ⟨i, n⟩ := B.exists_ne x.pair; exact ⟨.inl (i, i), mul_ne_zero (pow_ne_zero _ n) (pow_ne_zero _ n)⟩
  · obtain ⟨i, n⟩ := B.exists_ne x.pair
    refine B.separates x.pair y.pair a (by simp only [pair_γ, coe_toK, det_flat, b]) (c * B.val y.pair i ^ (2 * e + 1) / B.val x.pair i ^ (2 * e + 1)) (funext fun j => ?_)
    have : B.val x.pair i ^ (2 * e + 1) * B.val x.pair j ^ 1 = c * (B.val y.pair i ^ (2 * e + 1) * B.val y.pair j ^ 1) := h (.inl (i, j))
    rw [Pi.smul_apply, smul_eq_mul]; field_simp; linear_combination this
  · have l : .span {ε} ≤ Ideal.comap (Hom.of (TrivSqZeroExt.fstHom 𝔊.k 𝔊.k 𝔊.k)).toRingHom ⊥ := by simp
    obtain ⟨i, n⟩ := B.exists_ne (x.pair.map _ l)
    rw [B.val_map] at n
    exact x.eq ▸ B.immersion x.pair _ fun j => pow_one (B.val x.pair j) ▸ snd_eq (a := B.val x.pair i ^ (2 * e + 1)) (by simpa using n) (h (.inl (i, j)))
  · rintro R _ _ J _ x I m _ ⟨i, rfl⟩
    rw [pow_mul, pow_mul I]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (Φ.mem s (by rw [mix, ite_eq_left rfl]; exact coeff_compose_mem (homog_poly Λ) m)) _)
  intro R _ _ J _ x I prime π l h a b
  by_contra out
  obtain ⟨K, _, _, _, g, inj⟩ := exists_closed 𝔊.k (R ⧸ I)
  obtain ⟨f, rfl⟩ : ∃ f : R →ₐ[𝔊.k] K, RingHom.ker f.toRingHom = I :=
    ⟨g.comp (Ideal.Quotient.mkₐ _ I), by ext; simp [map_eq_zero_iff g inj, Ideal.Quotient.eq_zero_iff_mem]⟩
  obtain ⟨i, ne⟩ := not_forall.1 fun z => not_hasZero Λ le.le o x.twist.twist _ π l ⟨(top x.B fun _ => w).map f.toRingHom a, Function.ne_iff.2 ⟨b, out⟩, z⟩
  obtain ⟨c, m, ne⟩ := mem K ((compose (top x.B fun _ => w) (x.twist.twist.poly o i Λ)).map f.toRingHom) _ ((homog_compose (homog_poly Λ) _).map _)
    (fun _ => (homog_poly Λ).map _) (fun z => ne (by
      have := congr(MvPolynomial.eval (Pi.single a 1) $z); rwa [map_compose, eval_compose, single_one_vecMul, map_zero] at this)) (not_hasZero Λ le.le o x.twist _ π l)
  rw [← Φ.map_mix] at ne
  exact ne (prime.mem_of_pow_mem (2 * B.Φ.deg) (by simpa only [Sum.elim_inr, Section.mul, pow_zero, mul_one] using! h _ ⟨(⟨c, m⟩, i), rfl⟩))

end ArthurParameters.Ground.Linear
