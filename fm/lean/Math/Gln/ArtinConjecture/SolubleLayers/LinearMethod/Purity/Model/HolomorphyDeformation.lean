import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Model.HolomorphyAverages
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Model.HolomorphyCorestriction
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Model.Positions
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Model.Blocks
namespace ArtinSoluble.L.Purity₂.Mod.HolomorphyAverages
open Blk (Weil weil gal recip H Conj ofChar IsSec IsFam)
variable {p N : ℕ} [Fact p.Prime] {B : Base p} {K L L' : LimitField p} {C Θ : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C]
  [IsUltrametricDist C] [CompleteSpace C] {c : Cocycle N B K C} (E : Space c)

theorem dense (F : PField p) [FiniteDimensional ℚ_[p] F] (t : PadicAbsoluteGaloisGroup₂ p) : ∃ s : Weil p, (gal s)⁻¹ * t ∈ F.fixingSubgroup :=
  (Blk.exists_weil_emb (t.toAlgHom.comp F.val)).imp fun s h x => (AlgEquiv.symm_apply_eq (gal s)).2 (h x).symm

variable (B L') in
theorem exists_galois [o : B.Over L'.toSubgroup] : ∃ (F : PField p) (_ : FiniteDimensional ℚ_[p] F), HasQuad F ∧ F.fixingSubgroup.Normal ∧
    F.fixingSubgroup.FiniteIndex ∧ ∀ g, F.fixingSubgroup ≤ (B.fld L' g).fixingSubgroup := by
  obtain ⟨⟨M, n⟩, le⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one L'.isOpen L'.one_mem
  have : B.Over M.toSubgroup := o.mono le
  have := M.toSubgroup.finiteIndex_of_finite_quotient
  refine ⟨B.fld M 1, inferInstance, inferInstance, ?_⟩
  simp only [B.fixingSubgroup_fld]
  exact ⟨n.comap _, Space.finiteIndex_comap _ _, fun g u (h : B.dec 1 u ∈ M) => le (n.conj_mem' (B.dec₀ u) (by simpa [B.dec_apply] using h) g)⟩

structure Data (L : LimitField p) (M : Submonoid (Θ → C)) (U : Set Θ) (o : Θ) (R : Θ → Θ → Prop) (χ : 𝔾 p → Cˣ) (ψ : Θ → 𝔾 p → Cˣ)
    (δ : Θ → BlockCharacters N B L' C) : Prop where
  le : L' ≤ L
  le_K : L ≤ K
  ne : U.Nonempty
  one : ∀ g, ψ o g = 1
  isChar : ∀ θ, IsChar L.toSubgroup (ψ θ)
  loc : ∀ g t, B.dec g t ∈ L → UnifLim M U (fun θ => (ψ θ (B.dec g t)).1) ∧ ∀ θ θ', R θ θ' → ψ θ (B.dec g t) = ψ θ' (B.dec g t)
  isBlk : ∀ θ, c.IsBlk (χ * ψ θ) (δ θ)
  ext : ∀ v i x, ∃ s : ∀ θ, H (δ θ v i), IsSec M U s ∧ s o = x ∧ ∀ θ θ', R θ θ' → E.inc v.emb i _ (s θ) = E.inc v.emb i _ (s θ')

variable {E} [B.Over L'.toSubgroup] {M : Submonoid (Θ → C)} {U : Set Θ} {o : Θ} {R : Θ → Θ → Prop} {χ : 𝔾 p → Cˣ} {ψ : Θ → 𝔾 p → Cˣ}
  {δ : Θ → BlockCharacters N B L' C} (D : Data E L M U o R χ ψ δ)
include D

set_option maxHeartbeats 800000 in
theorem Data.exists_loc (b : 𝔾 p) (i : Fin N) : ∃ Λ : E.V →ₗ[C] Θ → E.V, (∀ x θ θ', R θ θ' → Λ x θ = Λ x θ') ∧
    (∀ t, B.dec b t ∈ L → ∀ x θ, Λ (E.σ t x) θ = (ψ θ (B.dec b t)).1 • E.σ t (Λ x θ)) ∧
    ∀ (v : B.PrimesAboveP L') (s : Weil p), b⁻¹ * (B.dec₀ (gal s) * v.emb) ∈ L → ∀ x, IsSec M U (fun θ => E.proj v.emb i (δ θ v i) (E.σ (gal s)⁻¹ (Λ x θ))) ∧
      E.proj v.emb i (δ o v i) (E.σ (gal s)⁻¹ (Λ x o)) = E.proj v.emb i (δ o v i) (E.σ (gal s)⁻¹ x) := by
  have : CharZero C := charZero_of_injective_algebraMap (algebraMap (PadicAlgCl p) C).injective
  obtain ⟨F, _, _, n, _, le⟩ := exists_galois B L'
  have inL {g u} (h : u ∈ (B.fld L' g).fixingSubgroup) : B.dec g u ∈ L := D.le (B.loc L' g ⟨u, h⟩).2
  have fit θ v := (D.isBlk θ).fits v i
  have fam v : IsFam M U (δ · v i) := (D.ext v i 0).elim fun _ h => h.1.isFam
  let A (v : B.PrimesAboveP L') (s : Weil p) : Prop := b⁻¹ * (B.dec₀ (gal s) * v.emb) ∈ L
  have mv {v s t} (h : A v s) (k : B.dec b (gal t) ∈ L) : A v (t * s) := by simpa [A, B.dec_apply, mul_assoc] using mul_mem k h
  have mv' {v s t} (h : A v s) (k : B.dec b (gal t) ∈ L) : A v (t⁻¹ * s) := mv h (by simpa)
  obtain ⟨J, _, ξ, inj, j1, j2⟩ : ∃ (J : Type) (_ : Fintype J) (ξ : J → PadicAbsoluteGaloisGroup₂ p → Cˣ), (∀ i j, (∀ u ∈ F.fixingSubgroup, ξ i u = ξ j u) → i = j) ∧
      (∀ v s, A v s → ∃ j, ∀ u ∈ F.fixingSubgroup, ξ j u = χ (B.dec v.emb ((gal s)⁻¹ * u * gal s))) ∧
      ∀ j, ∃ v s, A v s ∧ ∀ u ∈ F.fixingSubgroup, ξ j u = χ (B.dec v.emb ((gal s)⁻¹ * u * gal s)) := by
    let X : Set (F.fixingSubgroup → Cˣ) := {f | ∃ v s, A v s ∧ ∀ u : F.fixingSubgroup, χ (B.dec v.emb ((gal s)⁻¹ * u * gal s)) = f u}
    have ch : IsChar L'.toSubgroup χ := by simpa [IsChar, D.one] using (D.isBlk o).isChar
    have fin : X.Finite := (Set.finite_range fun (q : 𝔾 p ⧸ L'.toSubgroup) (u : F.fixingSubgroup) => χ (B.dec q.out u)).subset fun f ⟨v, s, _, h⟩ => by
      obtain ⟨l, e⟩ := QuotientGroup.mk_out_eq_mul L'.toSubgroup (B.dec₀ (gal s) * v.emb)
      refine ⟨QuotientGroup.mk (B.dec₀ (gal s) * v.emb), funext fun u => ?_⟩
      simp only [e, ← h]
      simpa [B.dec_apply, mul_assoc] using ch.conj l⁻¹.2 (B.loc L' v.emb ⟨_, le _ (n.conj_mem' _ u.2 (gal s))⟩).2
    have ex (j : X) : ∃ v s, A v s ∧ ∀ u : F.fixingSubgroup, χ (B.dec v.emb ((gal s)⁻¹ * u * gal s)) = j.1 u := j.2
    choose v s a e using ex
    exact ⟨X, fin.fintype, fun j u => χ (B.dec (v j).emb ((gal (s j))⁻¹ * u * gal (s j))),
      fun i j h => Subtype.ext (funext fun u => by rw [← e, ← e]; exact h u u.2),
      fun v s a => ⟨⟨_, v, s, a, fun _ => rfl⟩, fun u h => e _ ⟨u, h⟩⟩, fun j => ⟨_, _, a j, fun _ _ => rfl⟩⟩
  have rel {v s j} (a : A v s) (e : ∀ u ∈ F.fixingSubgroup, ξ j u = χ (B.dec v.emb ((gal s)⁻¹ * u * gal s))) (θ) :
      Rel B K v.emb b v.K F s ((χ * ψ θ) ∘ B.dec v.emb) fun u => ξ j u * ψ θ (B.dec b u) :=
    ⟨D.le_K a, fun u h => le _ (n.conj_mem' u h _), fun u h => by
      rw [e u h, ← dec_conj B v.emb b (gal s), (D.isChar θ).conj a (inL (le _ (n.conj_mem' u h _)))]; rfl⟩
  have ex θ j : ∃ η : Fˣ →ₜ* Cˣ, c.Fits b i η fun u => ξ j u * ψ θ (B.dec b u) := let ⟨v, s, a, e⟩ := j2 j; (rel a e θ).exists_fits (fit θ v)
  choose η fit' using ex
  have orth {v s j} (a : A v s) (e : ∀ u ∈ F.fixingSubgroup, ξ j u = χ (B.dec v.emb ((gal s)⁻¹ * u * gal s)))
      {j'} (ne : j' ≠ j) (θ) (f : E.V →ₗ[C] H (δ θ v i))
      (f1 : ∀ u ∈ v.K.fixingSubgroup, ∀ x, (((χ * ψ θ) ∘ B.dec v.emb) u).1 • f (E.σ u x) = f x) (x) :
      f (E.σ (gal s)⁻¹ (E.inc b i (η θ j') x)) = 0 := by_contra fun z => ne <| inj _ _ fun u h => mul_right_cancel <|
    (kill (f ∘ₗ E.σ (gal s)⁻¹) (by
      refine Eq.trans (congrArg _ ?_) (f1 _ ((rel (j := j) a e θ).sub u h) _)
      simp) (E.inc_mem (fit' θ j') x u h) z).trans ((rel a e θ).eq u h).symm
  obtain ⟨𝒢, mem⟩ : ∃ 𝒢 : Submodule C (Θ → E.V), ∀ {y}, y ∈ 𝒢 ↔ (∀ θ θ', R θ θ' → y θ = y θ') ∧
      ∀ v s, A v s → IsSec M U fun θ => E.proj v.emb i (δ θ v i) (E.σ (gal s)⁻¹ (y θ)) := by
    refine ⟨⟨⟨⟨{y | (∀ θ θ', R θ θ' → y θ = y θ') ∧ ∀ v s, A v s → IsSec M U fun θ => E.proj v.emb i (δ θ v i) (E.σ (gal s)⁻¹ (y θ))},
      fun h k => ⟨fun θ θ' r => congrArg₂ (· + ·) (h.1 θ θ' r) (k.1 θ θ' r), fun v s a => ?_⟩⟩, fun _ _ _ => rfl, fun v _ _ => ?_⟩,
      fun z _ h => ⟨fun θ θ' r => congrArg (z • ·) (h.1 θ θ' r), fun v s a => ?_⟩⟩, Iff.rfl⟩
    · simpa using (h.2 v s a).add (k.2 v s a)
    · simpa using (fam v).isSec_zero
    · simpa using (h.2 v s a).smul (.const z)
  obtain ⟨τ, hτ⟩ : ∃ τ : PadicAbsoluteGaloisGroup₂ p → (Θ → E.V) →ₗ[C] Θ → E.V, ∀ t y θ, τ t y θ = (ψ θ (B.dec b t)).1 • E.σ t (y θ) :=
    ⟨fun t => .pi fun θ => (ψ θ (B.dec b t)).1 • E.σ t ∘ₗ .proj θ, fun _ _ _ => rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : Subgroup (PadicAbsoluteGaloisGroup₂ p), ∀ t, t ∈ G ↔ B.dec b t ∈ L := ⟨L.toSubgroup.comap (B.dec b).toMonoidHom, fun _ => .rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : Weil p →* PadicAbsoluteGaloisGroup₂ p, ∀ s, γ s = gal s := ⟨.mk' gal (map_mul _), fun _ => rfl⟩
  have key := fun d m st => exists_equiv (J := J) E.σ (fun u h => (hG u).2 (inL (le b h))) γ d τ m 𝒢 st (.proj o) (by simp [hτ, D.one]) ξ inj
    (fun j => E.inc b i (η o j) ∘ₗ E.proj b i _) (fun j u h x => by simpa [D.one] using congrArg (E.inc b i _) (E.proj_σ (fit' o j) u h x))
    (fun j x u h => by simpa [D.one] using E.inc_mem (fit' o j) _ u h) {w | ∃ v s x, A v s ∧ E.σ (gal s) (E.inc v.emb i (δ o v i) x) = w}
  simp only [hG, hγ, mem, funext_iff, Pi.smul_apply, hτ, LinearMap.proj_apply, LinearMap.comp_apply] at key
  refine (key (dense F) (fun s h t k y θ => ?_) (fun t m y h => ⟨fun θ θ' r => ?_, fun v s a => ?_⟩) ?_ ?_).imp fun Λ ⟨h1, h2, h3⟩ =>
    ⟨fun x => (h1 x).1, h2, fun v s a x => ⟨(h1 x).2 v s a, h3 (E.proj v.emb i (δ o v i) ∘ₗ E.σ (gal s)⁻¹) (fun T T1 T2 t m x => ?last) x⟩⟩ <;> clear key
  case last =>
    suffices ∀ s, A v s → ∑ j, E.proj v.emb i (δ o v i) (E.σ (gal s)⁻¹ (T (E.inc b i (η o j) (E.proj b i _ x)))) = E.proj v.emb i _ (E.σ (gal s)⁻¹ x) by
      simpa using this _ (mv' a m)
    intro s a
    obtain ⟨j, e⟩ := j1 v s a
    let f := E.proj v.emb i (δ o v i) ∘ₗ E.σ (gal s)⁻¹ ∘ₗ T ∘ₗ E.σ (gal s)
    have f1 (u) (h : u ∈ v.K.fixingSubgroup) (x) : (((χ * ψ o) ∘ B.dec v.emb) u).1 • f (E.σ u x) = f x := by
      refine Eq.trans (congrArg _ (congrArg (E.proj v.emb i (δ o v i)) ?_)) (E.proj_σ (fit o v) u h _)
      simpa using congrArg (E.σ (gal s)⁻¹) (T1 (gal s * u * (gal s)⁻¹)
        (by simpa [B.dec_apply, mul_assoc] using L.mul_mem (L.mul_mem a (inL h)) (L.inv_mem a)) (E.σ (gal s) x))
    rw [Fintype.sum_eq_single j fun j' ne => ?_]
    · simpa [f] using (rel a e o).retract (fit o v) (fit' o j) E f f1 (fun x => by simp [f, T2 _ ⟨v, s, x, a, rfl⟩, E.proj_inc (fit o v)]) x
    · simpa [f] using orth a e ne o f f1 (E.proj b i _ x)
  · simp [D.isChar θ _ h _ k, mul_smul]
  · rw [h.1 θ θ' r, (D.loc _ _ m).2 θ θ' r]
  · simpa using (h.2 v _ (mv' a m)).smul (D.loc _ _ m).1
  · rintro t m _ ⟨v, s, x, a, rfl⟩; exact ⟨v, _, x, mv a m, by simp⟩
  · rintro _ ⟨v, s, x, a, rfl⟩
    obtain ⟨j, e⟩ := j1 v s a
    obtain ⟨y, sec, rfl, loc⟩ := D.ext v i x
    have cj θ := (rel a e θ).conj (fit θ v) (fit' θ j)
    have eq θ := E.inc_pull (fit θ v) (fit' θ j) (cj θ) (D.le_K a) (y θ)
    obtain ⟨z, hz, eq⟩ : ∃ z : ∀ θ, H (η θ j), IsSec M U z ∧ ∀ θ, E.σ (gal s) (E.inc v.emb i _ (y θ)) = E.inc b i _ (z θ) :=
      ⟨_, (sec.pull cj).smul (.const (c.c s v.emb i).1), fun θ => by rw [eq, map_smul]⟩
    refine ⟨j, by rw [eq, E.proj_inc (fit' o j)], fun θ => E.inc b i _ (z θ), ⟨fun θ θ' r => by simp only [← eq, loc θ θ' r], fun v' s' a' => ?_⟩,
      (eq o).symm, fun u h θ => (smul_smul ..).trans (E.inc_mem (fit' θ j) _ u h)⟩
    obtain ⟨j', e'⟩ := j1 v' s' a'
    obtain rfl | ne := eq_or_ne j j'
    · exact isSec_proj E (rel a' e') (fit · v') (fit' · j) D.ne (fam v') hz
    · exact (fam v').isSec_zero.congr fun θ _ => (orth a' e' ne θ _ (E.proj_σ (fit θ v')) _).symm

omit D [B.Over L'.toSubgroup] in
variable (E L) in
theorem exists_spread : ∃ (b : 𝔾 p → 𝔾 p) (d : 𝔾 p → Weil p), (∀ g, (b g)⁻¹ * (B.dec₀ (gal (d g)) * g) ∈ L) ∧
    ∀ (ψ : 𝔾 p → Cˣ) (Λ : 𝔾 p → Fin N → E.V →ₗ[C] E.V), IsChar L.toSubgroup ψ →
      (∀ b i t, B.dec b t ∈ L → ∀ x, Λ b i (E.σ t x) = (ψ (B.dec b t)).1 • E.σ t (Λ b i x)) →
      ∃ Φ : E.pre.Deform L.toSubgroup ψ, ∀ (r : Row p N) x, Φ.loc r x = E.σ (gal (d r.g))⁻¹ (Λ (b r.g) r.i (E.σ (gal (d r.g)) x)) := by
  obtain ⟨b, b1, b2, ex⟩ : ∃ b : 𝔾 p → 𝔾 p, (∀ t g, b (B.dec₀ t * g) = b g) ∧ (∀ g, ∀ l ∈ L, b (g * l) = b g) ∧
      ∀ g, ∃ d : Weil p, (b g)⁻¹ * (B.dec₀ (gal d) * g) ∈ L := by
    refine ⟨fun g => (B.pr L g).emb, fun t g => congrArg Base.PrimesAboveP.emb (B.pr_eq_iff_exists_mul.2 ⟨t, 1, one_mem _, by simp⟩).symm,
      fun g l h => congrArg Base.PrimesAboveP.emb (B.pr_eq_iff_exists_mul.2 ⟨1, l, h, by simp⟩).symm, fun g => ?_⟩
    obtain ⟨t, l, h, e⟩ := B.pr_eq_iff_exists_mul.1 (B.pr L g).prime_of_embedding_eq.symm
    refine (dense (B.fld L g) t).imp fun s m => ?_
    simpa [e, B.dec_apply, mul_assoc] using L.inv_mem (L.mul_mem (B.loc L g ⟨_, m⟩).2 h)
  obtain ⟨d, d1, d2⟩ : ∃ d : 𝔾 p → Weil p, (∀ g, (b g)⁻¹ * (B.dec₀ (gal (d g)) * g) ∈ L) ∧ ∀ g, ∀ l ∈ L, d (g * l) = d g :=
    ⟨_, fun g => Classical.epsilon_spec (ex g), fun g l h => by simp only [b2 g l h, ← mul_assoc, mul_mem_cancel_right h]⟩
  refine ⟨b, d, d1, fun ψ Λ ch eq => ⟨⟨fun r => E.σ (gal (d r.g))⁻¹ ∘ₗ Λ (b r.g) r.i ∘ₗ E.σ (gal (d r.g)), fun l h r => ?_,
    fun r => (ψ ((b r.g)⁻¹ * (B.dec₀ (gal (d r.g)) * r.g)))⁻¹.1, fun _ => Units.ne_zero _, fun l h r => ?_, fun e h t g i => ?_⟩, fun _ _ => rfl⟩⟩
  · simp only [Row.smul_def, b2 _ _ (L.inv_mem h), d2 _ _ (L.inv_mem h)]
  · simp only [Row.smul_def, b2 _ _ (L.inv_mem h), d2 _ _ (L.inv_mem h), ← mul_assoc _ _ l⁻¹, ch _ (d1 _) _ (L.inv_mem h), ch.map_inv h]
    simp
  · have m := d1 (B.dec₀ t * g)
    simp only [b1, h t g i, LinearMap.comp_apply] at m ⊢
    generalize gal (d (B.dec₀ t * g)) = d' at m ⊢
    have k : B.dec (b g) (d' * t * (gal (d g))⁻¹) = (b g)⁻¹ * (B.dec₀ d' * (B.dec₀ t * g)) * ((b g)⁻¹ * (B.dec₀ (gal (d g)) * g))⁻¹ := by
      simp [B.dec_apply, mul_assoc]
    have := eq (b g) i _ (k ▸ mul_mem m (inv_mem (d1 g))) (E.σ (gal (d g)) (e ⟨g, i⟩))
    rw [k, ch _ m _ (L.inv_mem (d1 g)), ch.map_inv (d1 g)] at this
    simp only [map_mul, Module.End.mul_apply, Representation.inv_self_apply] at this
    simp [this, mul_smul]

theorem Data.exists_deform (z : Θ → C) : ∃ Φ : ∀ θ, E.pre.Deform L.toSubgroup (ψ θ), (∀ θ θ', R θ θ' → z θ = z θ' → (Φ θ).loc = (Φ θ').loc) ∧
    ∀ x, ∃ s : ∀ θ, Multivectors.Position (δ θ), (∀ a, IsSec M U (s · a) ∧ s o a = E.pos _ x a) ∧ ∀ θ, E.pos (δ θ) ((Φ θ).pt x) = fun a => z θ • s θ a := by
  obtain ⟨b, d, m, h⟩ := exists_spread L E
  choose Λ h1 h2 h3 using D.exists_loc
  choose Φ e using fun θ => h (ψ θ) (fun b i => z θ • LinearMap.proj θ ∘ₗ Λ b i) (D.isChar θ) fun b i t k x => by simp [h2 b i t k, smul_comm (z θ)]
  refine ⟨Φ, fun θ θ' r k => by ext; simp [e, k, h1 _ _ _ θ θ' r], fun x =>
    ⟨fun θ => E.pos _ fun r => E.σ (gal (d r.g))⁻¹ (Λ (b r.g) r.i (E.σ (gal (d r.g)) (x r)) θ), fun a => ?_,
      fun θ => funext fun a => by simp [Space.pos_apply, PreBlocks.Deform.pt, e]⟩⟩
  simpa [Space.pos_apply, show (row a).i = a.2.1 from rfl] using h3 (b (row a).g) a.2.1 a.1 (d (row a).g * rep _ a.2.2)
    (by simp only [map_mul, mul_assoc]; exact m (row a).g) (E.σ (gal (d (row a).g)) (x (row a)))

end ArtinSoluble.L.Purity₂.Mod.HolomorphyAverages
