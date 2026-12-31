import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.Adequacy.TameCase
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

noncomputable section
namespace PolarisedDeformation
namespace ha
variable {l : ℕ} [Fact l.Prime]

lemma th_hom {H : Subgroup G} {θ : G → (Ol l)ˣ} (h : IsHom H (c1 θ)) {a b : G} (ha : a ∈ H)
    (hb : b ∈ H) : θ (a * b) = θ a * θ b := by
  have := congrArg (fun M : GL (Fin 1) (Ol l) => M.val 0 0) (h a ha b hb)
  simp only [c1, TensorProductLifting.dg, Units.val_mul, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq] at this
  exact Units.ext this

lemma th_pow {H : Subgroup G} {θ : G → (Ol l)ˣ} (h : IsHom H (c1 θ)) {a : G} (ha : a ∈ H) (N : ℕ) :
    θ (a ^ N) = θ a ^ N := by
  induction N with
  | zero =>
    have := th_hom h H.one_mem H.one_mem
    simp only [mul_one] at this
    simpa using (mul_eq_left.1 this.symm)
  | succ N ih => rw [pow_succ, th_hom h (H.pow_mem ha _) ha, ih, pow_succ]

lemma res_ne {p : ℕ} (hp : p.Prime) (hpl : p ≠ l) {a b : (Ol l)ˣ} (ha : a ^ p = 1) (hb : b ^ p = 1)
    (hab : a ≠ b) : IsLocalRing.residue (Ol l) a ≠ IsLocalRing.residue (Ol l) b := fun e => by
  set u : (Ol l)ˣ := a * b⁻¹
  have up : u ^ p = 1 := by rw [mul_pow, ha, inv_pow, hb, inv_one, mul_one]
  have u1 : (u : Ol l) ≠ 1 := fun h => hab (by
    have : u = 1 := Units.ext h
    rwa [mul_inv_eq_one] at this)
  have ru : IsLocalRing.residue (Ol l) u = 1 := by
    have hb0 : IsLocalRing.residue (Ol l) (b : Ol l) ≠ 0 :=
      (IsLocalRing.residue_ne_zero_iff_isUnit _).2 b.isUnit
    simp only [u, Units.val_mul, map_mul, e]
    rw [← map_mul, Units.mul_inv, map_one]
  have g1 := mul_geom_sum (u : Ol l) p
  rw [← Units.val_pow_eq_pow_val, up, Units.val_one, sub_self, mul_eq_zero,
    or_iff_right (sub_ne_zero.2 u1)] at g1
  have g2 := congrArg (IsLocalRing.residue (Ol l)) g1
  simp only [map_sum, map_pow, ru, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one, map_zero] at g2
  exact hpl ((Nat.prime_dvd_prime_iff_eq Fact.out hp).1 ((CharP.cast_eq_zero_iff _ l p).1 g2)).symm

end ha
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

noncomputable section
namespace PolarisedDeformation
namespace ha
variable {l : ℕ} [Fact l.Prime]

lemma th_conj {H : Subgroup G} {θ : G → (Ol l)ˣ} (h : IsHom H (c1 θ)) {a b : G} (ha : a ∈ H)
    (hb : b ∈ H) : θ (a * b * a⁻¹) = θ b := by
  have e1 := th_hom h (H.mul_mem ha hb) (H.inv_mem ha)
  have e2 := th_hom h ha hb
  have e3 := th_hom h ha (H.inv_mem ha)
  rw [mul_inv_cancel] at e3
  have e4 : θ 1 = 1 := by
    have := th_hom h H.one_mem H.one_mem
    rw [mul_one] at this
    exact (mul_eq_left.1 this.symm)
  rw [e4] at e3
  rw [e1, e2, mul_comm (θ a), mul_assoc, ← e3, mul_one]

lemma decomposition_conj_mem_inertia {P : Ideal Zb} {g h : G} (hg : g ∈ Dec P) (hh : h ∈ Ine P) : g * h * g⁻¹ ∈ Ine P := by
  have := mem_Ine_smul (P := P) (g := g) (x := g * h * g⁻¹)
  rw [mem_Dec.1 hg] at this
  exact this.2 (by simpa [mul_assoc] using hh)

theorem residual_tensor_induced_irreducible {c : ℕ} {L M Mt L₂ : Fld} [NumberField M] {σ : Fin c → G} {ι : Ql l ≃+* ℂ} {e : ℕ}
    {w : Fin c → ℤ} {D : Set (Ideal Zb)} {θ : G → (Ol l)ˣ} {W : Rep c (Ol l)} {χ : AutomorphicRepresentationsGL.Cusp M (Fin 1)}
    (har : HarrisFields c L M Mt L₂ σ) (fil : Fil L M Mt L₂ σ ι e w D θ W χ) (dv : IsSplitPlaceSetAwayFromEll l L D) {P : Ideal Zb}
    (hPD : P ∈ D) {n : ℕ} {ρ : Rep n (Ol l)}
    (hN : ∀ p : ℕ, p.Prime → (p : Zb) ∈ P → ∃ N, N.Coprime p ∧ ∀ h ∈ Ine P ⊓ Gal L, red ρ (h ^ N) = 1)
    (irrρ : Irr (Gal Mt ⊓ Gal (cyc l)) (red ρ)) (irrW : Irr (Gal L ⊓ Gal (cyc l)) (red W)) :
    Irr (Gal L ⊓ Gal (cyc l)) (red (tn ρ W)) := by
  have eq : red (tn ρ W) = fun g => TameTaylorWilesSystems.kroneckerGLUnequalRank (red ρ g) (red W g) := funext (red_tensor_eq_kroneckerGLUnequalRank ρ W)
  rw [eq]
  have L2L : Gal L₂ ≤ Gal L := by
    rcases har.two with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h]
    · exact Gal_anti h.2.2.2.1
  have σL : ∀ j, σ j ∈ Gal L := fun j => L2L (har.mem j).1
  have MtM : Gal Mt ≤ Gal M := by rw [har.cap]; exact inf_le_left
  have ML : Gal M ≤ Gal L := Gal_anti har.le
  have kpL : Gal L ≤ Gal (kp L) := Gal_anti inf_le_left
  have thom : IsHom (Gal M) (c1 θ) := fil.att.1.1
  have redW : ∀ g ∈ Gal L, ∀ i j, (red W g).val i j = if (σ i)⁻¹ * g * σ j ∈ Gal M then
      IsLocalRing.residue (Ol l) (θ ((σ i)⁻¹ * g * σ j) : Ol l) else 0 := fun g hg i j => by
    show IsLocalRing.residue (Ol l) ((W g).val i j) = _
    rw [fil.ind g hg i j]; split_ifs <;> simp
  have uniq : ∀ g ∈ Gal L, ∀ i i', (σ i)⁻¹ * g ∈ Gal M → (σ i')⁻¹ * g ∈ Gal M → i = i' :=
    fun g hg i i' h1 h2 => by
      obtain ⟨j, -, hu⟩ := har.rep g hg
      rw [hu i h1, hu i' h2]
  have conjugation₂ : ∀ i, ∀ h ∈ Gal Mt, (σ i)⁻¹ * h * σ i ∈ Gal Mt := fun i h hh => by
    have := har.nor (σ i)⁻¹ (kpL (inv_mem (σL i))) h hh
    simpa using this
  have hdiag : ∀ h ∈ Gal Mt, ∀ i j, i ≠ j → (red W h).val i j = 0 := fun h hh i j hij => by
    rw [redW h (ML (MtM hh)), if_neg]
    intro hm
    have : (σ i)⁻¹ * σ j ∈ Gal M := by
      have := mul_mem (inv_mem (MtM (conjugation₂ i h hh))) hm
      convert this using 1; group
    exact hij (uniq (σ j) (σL j) i j this (by simp))
  have hP := dv.max P hPD
  have hl := dv.ne P hPD
  refine irr_ind (H₁ := Gal Mt ⊓ Gal (cyc l)) irrW (fun g hg j => ?_)
    (inf_le_inf_right _ (MtM.trans ML)) (fun h hh => hdiag h hh.1) irrρ (fun i j hij => ?_)
  · obtain ⟨i, hi, -⟩ := har.rep (g * σ j) (mul_mem hg.1 (σL j))
    refine ⟨i, fun i' hi' => ?_⟩
    rw [redW g hg.1, if_neg]
    intro hm
    exact hi' (uniq (g * σ j) (mul_mem hg.1 (σL j)) i' i (by rwa [← mul_assoc]) hi)
  obtain ⟨-, w2, p, hp, hpP, -, hθp, w4⟩ := fil.wild P hPD
  obtain ⟨gi, hgi, mi⟩ := w2 i
  obtain ⟨gj, hgj, mj⟩ := w2 j
  have gnot : gj⁻¹ * gi ∉ Gal M := fun hg => hij (uniq (σ i) (σL i) j i (by
    have := mul_mem (mul_mem mj hg) (inv_mem mi)
    convert this using 1; group) (by simp)).symm
  have globalLocalStatement_holds : gj⁻¹ * gi ∈ loc L P := mul_mem (inv_mem hgj) hgi
  obtain ⟨h', hh', hne⟩ := w4 _ globalLocalStatement_holds gnot
  have h0I : gi * h' * gi⁻¹ ∈ Ine P := decomposition_conj_mem_inertia hgi.1 hh'.1
  have h0M : gi * h' * gi⁻¹ ∈ Gal Mt := har.nor gi (kpL hgi.2) h' hh'.2
  obtain ⟨N, hNp, hN1⟩ := hN p hp hpP
  have hI : (gi * h' * gi⁻¹) ^ N ∈ Ine P := pow_mem h0I N
  have hMt : (gi * h' * gi⁻¹) ^ N ∈ Gal Mt := pow_mem h0M N
  refine ⟨(gi * h' * gi⁻¹) ^ N, Subgroup.mem_inf.2 ⟨ML (MtM hMt), x_cyc hP hl hI⟩,
    hN1 _ ⟨h0I, ML (MtM h0M)⟩, hdiag _ hMt, ?_⟩
  have ent : ∀ k, (red W ((gi * h' * gi⁻¹) ^ N)).val k k =
      IsLocalRing.residue (Ol l) (θ ((σ k)⁻¹ * (gi * h' * gi⁻¹) * σ k) ^ N : (Ol l)ˣ) := fun k => by
    rw [redW _ (ML (MtM hMt)), if_pos (MtM (conjugation₂ k _ hMt))]
    congr 2
    rw [← th_pow thom (MtM (conjugation₂ k _ h0M))]
    have cp : ∀ (a b : G) (N : ℕ), a⁻¹ * b ^ N * a = (a⁻¹ * b * a) ^ N := fun a b N => by
      induction N with
      | zero => simp
      | succ N ih => rw [pow_succ, pow_succ, ← ih]; group
    rw [cp]
  have ei : θ ((σ i)⁻¹ * (gi * h' * gi⁻¹) * σ i) = θ h' := by
    rw [show (σ i)⁻¹ * (gi * h' * gi⁻¹) * σ i = ((σ i)⁻¹ * gi) * h' * ((σ i)⁻¹ * gi)⁻¹ by group]
    exact th_conj thom mi (MtM hh'.2)
  have gh : gj⁻¹ * gi * h' * (gj⁻¹ * gi)⁻¹ ∈ Gal Mt := har.nor _ (kpL globalLocalStatement_holds.2) h' hh'.2
  have ej : θ ((σ j)⁻¹ * (gi * h' * gi⁻¹) * σ j) = θ (gj⁻¹ * gi * h' * (gj⁻¹ * gi)⁻¹) := by
    rw [show (σ j)⁻¹ * (gi * h' * gi⁻¹) * σ j =
      ((σ j)⁻¹ * gj) * (gj⁻¹ * gi * h' * (gj⁻¹ * gi)⁻¹) * ((σ j)⁻¹ * gj)⁻¹ by group]
    exact th_conj thom mj (MtM gh)
  rw [ent, ent, ei, ej]
  have p1 : θ h' ^ p = 1 := hθp h' hh'
  have p2 : θ (gj⁻¹ * gi * h' * (gj⁻¹ * gi)⁻¹) ^ p = 1 :=
    hθp _ ⟨decomposition_conj_mem_inertia globalLocalStatement_holds.1 hh'.1, gh⟩
  refine res_ne hp (fun e => hl (by rw [← e]; exact hpP)) (by rw [← pow_mul, mul_comm, pow_mul, p1, one_pow])
    (by rw [← pow_mul, mul_comm, pow_mul, p2, one_pow]) fun e => hne ?_
  have q1 : (θ h' * (θ (gj⁻¹ * gi * h' * (gj⁻¹ * gi)⁻¹))⁻¹) ^ N = 1 := by
    rw [mul_pow, e, inv_pow, mul_inv_cancel]
  have q2 : (θ h' * (θ (gj⁻¹ * gi * h' * (gj⁻¹ * gi)⁻¹))⁻¹) ^ p = 1 := by
    rw [mul_pow, p1, inv_pow, p2, inv_one, mul_one]
  have q3 := pow_gcd_eq_one.2 ⟨q1, q2⟩
  rw [hNp.gcd_eq_one, pow_one, mul_inv_eq_one] at q3
  exact q3.symm

end ha
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

noncomputable section
namespace PolarisedDeformation
namespace ha
variable {l : ℕ} [Fact l.Prime]

lemma conj_perm {a : ℕ} (σ : Equiv.Perm (Fin a)) : ∃ X : GL (Fin a) (kl l),
    ∀ M : GL (Fin a) (kl l), (X * M * X⁻¹).val = M.val.submatrix σ σ := by
  let X : GL (Fin a) (kl l) := ⟨σ.permMatrix (kl l), σ⁻¹.permMatrix (kl l),
    by rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one],
    by rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]⟩
  refine ⟨X, fun M => ?_⟩
  have hX : (X⁻¹).val = σ⁻¹.permMatrix (kl l) := rfl
  rw [Units.val_mul, Units.val_mul, hX]
  change σ.toPEquiv.toMatrix * M.val * σ⁻¹.toPEquiv.toMatrix = _
  rw [PEquiv.toMatrix_toPEquiv_mul]
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ j)]
  · simp [PEquiv.toMatrix_apply]
  · intro b _ hb
    simp only [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
    rw [if_neg, mul_zero]
    intro h; apply hb; rw [← h]; simp
  · simp

lemma as_transfer {a b : ℕ} (s : Fin a ≃ Fin b) {ρ : Rep a (kl l)} {ρ' : Rep b (kl l)}
    {H : Subgroup G} (hs : ∀ g i j, (ρ' g).val i j = (ρ g).val (s.symm i) (s.symm j))
    (h : TameTaylorWilesSystems.IsAdequateSpanning (ρ '' (H : Set G))) : TameTaylorWilesSystems.IsAdequateSpanning (ρ' '' (H : Set G)) := by
  obtain rfl : a = b := by simpa using Fintype.card_congr s
  obtain ⟨X, hX⟩ := conj_perm (l := l) s.symm
  have e : ρ' '' (H : Set G) = (fun g => X * g * X⁻¹) '' (ρ '' (H : Set G)) := by
    rw [Set.image_image]
    refine Set.image_congr fun g _ => Units.ext ?_
    rw [hX]; ext i j; exact hs g i j
  rw [e]; exact ((TameTaylorWilesSystems.adAll.2.1 a l _).2.2 X).1 h

lemma irr_transfer {a b : ℕ} (s : Fin a ≃ Fin b) {k : Type} [Field k] {ρ : Rep a k} {ρ' : Rep b k}
    {H : Subgroup G} (hs : ∀ g i j, (ρ' g).val i j = (ρ g).val (s.symm i) (s.symm j))
    (h : Irr H ρ) : Irr H ρ' :=
  irr_reindex s.symm (fun g i j => hs g i j) h

lemma residual_tensor_isHom {m c : ℕ} {H : Subgroup G} {r : Rep m (Ol l)} {w : Rep c (Ol l)}
    (h1 : IsHom H (red r)) (h2 : IsHom H (red w)) : IsHom H (red (tn r w)) := fun a ha b hb => by
  rw [red_tensor_eq_kroneckerGLUnequalRank, red_tensor_eq_kroneckerGLUnequalRank, red_tensor_eq_kroneckerGLUnequalRank, h1 a ha b hb, h2 a ha b hb, kroneckerGLUnequalRank_mul]

lemma exists_kronecker_subgroup_not_dvd_card {m c : ℕ} (U₁ : Subgroup (GL (Fin m) (kl l))) (U₂ : Subgroup (GL (Fin c) (kl l)))
    (n1 : ¬ l ∣ Nat.card U₁) (n2 : ¬ l ∣ Nat.card U₂) :
    ∃ R : Subgroup (GL (Fin (m * c)) (kl l)), ¬ l ∣ Nat.card R ∧ ∀ a ∈ U₁, ∀ b ∈ U₂, TameTaylorWilesSystems.kroneckerGLUnequalRank a b ∈ R := by
  let f : U₁ × U₂ →* GL (Fin (m * c)) (kl l) :=
    { toFun := fun p => TameTaylorWilesSystems.kroneckerGLUnequalRank p.1.val p.2.val
      map_one' := by simp [kroneckerGLUnequalRank_one]
      map_mul' := fun p q => by simp [kroneckerGLUnequalRank_mul] }
  refine ⟨f.range, fun hd => ?_, fun a ha b hb => ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩⟩
  have := hd.trans (Subgroup.card_range_dvd f)
  rw [Nat.card_prod] at this
  rcases (Nat.Prime.dvd_mul Fact.out).1 this with h | h
  · exact n1 h
  · exact n2 h

lemma as_prime {N : ℕ} {ρ : Rep N (kl l)} {H : Subgroup G} (hom : IsHom H ρ) (irr : Irr H ρ)
    (hN : 0 < N) (U : Subgroup (GL (Fin N) (kl l))) (nd : ¬ l ∣ Nat.card U)
    (mem : ∀ g ∈ H, ρ g ∈ U) : TameTaylorWilesSystems.IsAdequateSpanning (ρ '' (H : Set G)) := by
  let f : H →* GL (Fin N) (kl l) := MonoidHom.mk' (fun g => ρ g) fun a b => hom _ a.2 _ b.2
  refine TameTaylorWilesSystems.adAll.2.2.1 N l H ρ f.range hN hom irr (by ext y; simp [f])
    fun hd => nd (hd.trans (Subgroup.card_dvd_of_le ?_))
  rintro _ ⟨g, rfl⟩
  exact mem g g.2

lemma irr_right {m c : ℕ} {k : Type} [Field k] {H : Subgroup G} {A : Rep m k} {B : Rep c k}
    (hm : 0 < m) (h : Irr H fun g => TameTaylorWilesSystems.kroneckerGLUnequalRank (A g) (B g)) : Irr H B := by
  intro V' hV'
  let V : Submodule k (Fin (m * c) → k) :=
    { carrier := {v | ∀ a : Fin m, (fun b => v (ee m c (a, b))) ∈ V'}
      add_mem' := fun {x y} hx hy a => V'.add_mem (hx a) (hy a)
      zero_mem' := fun a => V'.zero_mem
      smul_mem' := fun t x hx a => V'.smul_mem t (hx a) }
  have st : ∀ g ∈ H, ∀ v ∈ V, (TameTaylorWilesSystems.kroneckerGLUnequalRank (A g) (B g)).val *ᵥ v ∈ V := fun g hg v hv a => by
    have : (fun b => ((TameTaylorWilesSystems.kroneckerGLUnequalRank (A g) (B g)).val *ᵥ v) (ee m c (a, b))) =
        ∑ a', (A g).val a a' • ((B g).val *ᵥ fun b' => v (ee m c (a', b'))) := by
      funext b
      rw [kroneckerGLUnequalRank_mulVec, Finset.sum_apply]
      simp only [Equiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Finset.mul_sum]
    rw [this]
    exact V'.sum_mem fun a' _ => V'.smul_mem _ (hV' g hg _ (hv a'))
  rcases h V st with e | e
  · left
    rw [eq_bot_iff]; intro u hu
    have hv : (fun x => if ((ee m c).symm x).1 = ⟨0, hm⟩ then u ((ee m c).symm x).2 else 0) ∈ V :=
      fun a => by
        by_cases ha : a = ⟨0, hm⟩
        · simpa [Equiv.symm_apply_apply, ha] using hu
        · convert V'.zero_mem using 1; funext b; simp [Equiv.symm_apply_apply, ha]
    rw [e, Submodule.mem_bot] at hv
    rw [Submodule.mem_bot]; funext b
    simpa [Equiv.symm_apply_apply] using congrFun hv (ee m c (⟨0, hm⟩, b))
  · right
    rw [eq_top_iff]; intro u _
    have hv : (fun x => u ((ee m c).symm x).2) ∈ V := by rw [e]; trivial
    simpa [Equiv.symm_apply_apply] using hv ⟨0, hm⟩

end ha
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing

noncomputable section
namespace PolarisedDeformation.hp
section lin
variable {k : Type} [Field k] {N : ℕ}

lemma line (V : Submodule k (Fin N → k))
    (hs : ∀ i j, i ≠ j → ∃ d : Fin N → k, d i ≠ d j ∧ ∀ v ∈ V, Matrix.diagonal d *ᵥ v ∈ V) : ∀ (n : ℕ)
    (v : Fin N → k), (Finset.univ.filter fun j => v j ≠ 0).card ≤ n → v ∈ V → ∀ i, v i ≠ 0 →
    Pi.single i 1 ∈ V := by
  intro n
  induction n with
  | zero =>
    intro v hc _ i hi
    rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hc
    exact absurd hi (hc (Finset.mem_univ i))
  | succ n ih =>
    intro v hc hv i hi
    by_cases hj : ∃ j, j ≠ i ∧ v j ≠ 0
    · obtain ⟨j, ji, vj⟩ := hj
      obtain ⟨d, dij, hV⟩ := hs i j ji.symm
      let w := Matrix.diagonal d *ᵥ v - d j • v
      have hw : w ∈ V := V.sub_mem (hV v hv) (V.smul_mem _ hv)
      have we : ∀ a, w a = (d a - d j) * v a := fun a => by
        simp [w, Matrix.mulVec_diagonal, sub_mul]
      refine ih w ?_ hw i (by rw [we]; exact mul_ne_zero (sub_ne_zero.2 dij) hi)
      have sub : (Finset.univ.filter fun a => w a ≠ 0) ⊆
          (Finset.univ.filter fun a => v a ≠ 0).erase j := fun a ha => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at ha ⊢
        rw [we] at ha
        refine ⟨fun e => ha (by rw [e, sub_self, zero_mul]), fun e => ha (by rw [e, mul_zero])⟩
      have := Finset.card_le_card sub
      rw [Finset.card_erase_of_mem (by simpa using vj)] at this
      omega
    · push Not at hj
      obtain ⟨c, hc⟩ : ∃ c, v i = c := ⟨_, rfl⟩
      have : v = c • Pi.single i 1 := funext fun a => by
        by_cases e : a = i
        · subst e; simp [hc]
        · simp [e, hj a e]
      have h2 : Pi.single i 1 = c⁻¹ • v := by
        rw [this, smul_smul, inv_mul_cancel₀ (hc ▸ hi), one_smul]
      rw [h2]; exact V.smul_mem _ hv

lemma irr_sep {H : Subgroup G} {r : Rep N k}
    (hs : ∀ i j, i ≠ j → ∃ h ∈ H, ∃ d : Fin N → k, d i ≠ d j ∧ (r h).val = Matrix.diagonal d)
    (tr : ∀ i j, ∃ g ∈ H, (r g).val i j ≠ 0 ∧ ∀ i', i' ≠ i → (r g).val i' j = 0) : Irr H r := by
  intro V hV
  by_cases h0 : V = ⊥
  · exact Or.inl h0
  right
  obtain ⟨v, hv, v0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨j, hj⟩ : ∃ i, v i ≠ 0 := by
    by_contra h; push Not at h; exact v0 (funext h)
  have e1 := line V (fun a b hab => by
    obtain ⟨h, hH, d, hd, e⟩ := hs a b hab
    exact ⟨d, hd, fun w hw => e ▸ hV h hH w hw⟩) _ v le_rfl hv j hj
  have all : ∀ i, Pi.single i (1 : k) ∈ V := fun i => by
    obtain ⟨g, hg, ne, z⟩ := tr i j
    have h1 := hV g hg _ e1
    have h2 : (r g).val *ᵥ Pi.single j (1 : k) = (r g).val i j • Pi.single i 1 := funext fun a => by
      rw [Matrix.mulVec_single_one]
      by_cases e : a = i
      · subst e; simp
      · simp [e, z a e]
    rw [h2] at h1
    have := V.smul_mem ((r g).val i j)⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ ne, one_smul] at this
  rw [eq_top_iff]
  intro w _
  rw [show w = ∑ j, w j • Pi.single j (1 : k) from by
    ext a; simp [Finset.sum_apply, Pi.single_apply]]
  exact V.sum_mem fun j _ => V.smul_mem _ (all j)

lemma irr_ent {H : Subgroup G} {r : Rep N k} (hh : IsHom H r) (hr : Irr H r) (i j : Fin N) :
    ∃ g ∈ H, (r g).val i j ≠ 0 := by
  by_contra hc
  push Not at hc
  let U : Submodule k (Fin N → k) :=
    { carrier := {v | ∀ g ∈ H, ((r g).val *ᵥ v) i = 0}
      add_mem' := fun {a b} ha hb g hg => by
        rw [Matrix.mulVec_add, Pi.add_apply, ha g hg, hb g hg, add_zero]
      zero_mem' := fun g _ => by simp
      smul_mem' := fun a v hv g hg => by
        rw [Matrix.mulVec_smul, Pi.smul_apply, hv g hg, smul_zero] }
  have hj : (Pi.single j 1 : Fin N → k) ∈ U := fun g hg => by
    rw [Matrix.mulVec_single_one]; exact hc g hg
  have one : r 1 = 1 := hh.one
  rcases hr U (fun h hH v hv g hg => by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← hh g hg h hH]
    exact hv _ (mul_mem hg hH)) with e | e
  · rw [e, Submodule.mem_bot] at hj
    simpa using congrFun hj j
  · have : (Pi.single i 1 : Fin N → k) ∈ U := by rw [e]; trivial
    have := this 1 H.one_mem
    simp [one] at this
end lin

section W
variable {l : ℕ} [Fact l.Prime] {c : ℕ} {L M Mt L₂ : Fld} [NumberField M] {σ : Fin c → G} {ι : Ql l ≃+* ℂ}
  {e : ℕ} {w : Fin c → ℤ} {D : Set (Ideal Zb)} {θ : G → (Ol l)ˣ} {W : Rep c (Ol l)} {χ : AutomorphicRepresentationsGL.Cusp M (Fin 1)}
  {P : Ideal Zb}

def tO (σ : Fin c → G) (θ : G → (Ol l)ˣ) (j : Fin c) (g : G) : (Ol l)ˣ := θ ((σ j)⁻¹ * g * σ j)

theorem wd (har : HarrisFields c L M Mt L₂ σ) (fil : Fil L M Mt L₂ σ ι e w D θ W χ) (hPD : P ∈ D) :
    ∃ p : ℕ, p.Prime ∧ (p : Zb) ∈ P ∧ (∀ g ∈ Gal Mt, W g = TensorProductLifting.dg (tO σ θ) g) ∧
      (∀ j, IsHom (Gal Mt) (tO σ θ j)) ∧ (∀ j, ∀ x ∈ Ine P ⊓ Gal Mt, tO σ θ j x ^ p = 1) ∧
      (∀ i j, i ≠ j → ∃ x ∈ Ine P ⊓ Gal Mt, tO σ θ i x ≠ tO σ θ j x) ∧
      (∀ g ∈ Gal L, ∀ j, ∃ i, ∀ i', i' ≠ i → (red W g).val i' j = 0) ∧
      (∀ i j, ∃ g ∈ loc L P, (red W g).val i j ≠ 0 ∧ ∀ i', i' ≠ i → (red W g).val i' j = 0) ∧
      (loc Mt P).relIndex (loc L P) = c := by
  have L2L : Gal L₂ ≤ Gal L := by
    rcases har.two with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h]
    · exact Gal_anti h.2.2.2.1
  have σL : ∀ j, σ j ∈ Gal L := fun j => L2L (har.mem j).1
  have MtM : Gal Mt ≤ Gal M := by rw [har.cap]; exact inf_le_left
  have ML : Gal M ≤ Gal L := Gal_anti har.le
  have kpL : Gal L ≤ Gal (kp L) := Gal_anti inf_le_left
  have thom : IsHom (Gal M) (c1 θ) := fil.att.1.1
  have redW : ∀ g ∈ Gal L, ∀ i j, (red W g).val i j = if (σ i)⁻¹ * g * σ j ∈ Gal M then
      residue (Ol l) (θ ((σ i)⁻¹ * g * σ j) : Ol l) else 0 := fun g hg i j => by
    show residue (Ol l) ((W g).val i j) = _
    rw [fil.ind g hg i j]; split_ifs <;> simp
  have uniq : ∀ g ∈ Gal L, ∀ i i', (σ i)⁻¹ * g ∈ Gal M → (σ i')⁻¹ * g ∈ Gal M → i = i' :=
    fun g hg i i' h1 h2 => by
      obtain ⟨j, -, hu⟩ := har.rep g hg
      rw [hu i h1, hu i' h2]
  have conjugation₂ : ∀ i, ∀ h ∈ Gal Mt, (σ i)⁻¹ * h * σ i ∈ Gal Mt := fun i h hh => by
    have := har.nor (σ i)⁻¹ (kpL (inv_mem (σL i))) h hh
    simpa using this
  have off : ∀ h ∈ Gal Mt, ∀ i j, i ≠ j → (σ i)⁻¹ * h * σ j ∉ Gal M := fun h hh i j hij hm => by
    have : (σ i)⁻¹ * σ j ∈ Gal M := by
      have := mul_mem (inv_mem (MtM (conjugation₂ i h hh))) hm
      convert this using 1; group
    exact hij (uniq (σ j) (σL j) i j this (by simp))
  have col : ∀ g ∈ Gal L, ∀ j, ∃ i, ∀ i', i' ≠ i → (red W g).val i' j = 0 := fun g hg j => by
    obtain ⟨i, hi, -⟩ := har.rep (g * σ j) (mul_mem hg (σL j))
    refine ⟨i, fun i' hi' => ?_⟩
    rw [redW g hg, if_neg]
    intro hm
    exact hi' (uniq (g * σ j) (mul_mem hg (σL j)) i' i (by rwa [← mul_assoc]) hi)
  obtain ⟨wL, w2, p, hp, hpP, -, hθp, w4⟩ := fil.wild P hPD
  choose gs hgs ms using w2
  have tg : ∀ j, ∀ y ∈ Gal Mt, tO σ θ j y = θ ((gs j)⁻¹ * y * gs j) := fun j y hy => by
    have m2 : (gs j)⁻¹ * y * gs j ∈ Gal Mt := by
      simpa using har.nor (gs j)⁻¹ (kpL (inv_mem (hgs j).2)) y hy
    rw [tO, show (σ j)⁻¹ * y * σ j = ((σ j)⁻¹ * gs j) * ((gs j)⁻¹ * y * gs j) * ((σ j)⁻¹ * gs j)⁻¹ by group]
    exact ha.th_conj thom (ms j) (MtM m2)
  refine ⟨p, hp, hpP, fun g hg => ?_, fun j a a1 b b1 => ?_, fun j x hx => ?_, fun i j hij => ?_, col,
    fun i j => ?_, ?_⟩
  · refine Units.ext (Matrix.ext fun i j => ?_)
    rw [TensorProductLifting.diagonalCharacters_val₂, fil.ind g (ML (MtM hg)) i j]
    by_cases e : i = j
    · subst e
      rw [if_pos (MtM (conjugation₂ i g hg)), Matrix.diagonal_apply_eq]; rfl
    · rw [if_neg (off g hg i j e), Matrix.diagonal_apply_ne _ e]
  · rw [tO, show (σ j)⁻¹ * (a * b) * σ j = ((σ j)⁻¹ * a * σ j) * ((σ j)⁻¹ * b * σ j) by group]
    exact ha.th_hom thom (MtM (conjugation₂ j a a1)) (MtM (conjugation₂ j b b1))
  · rw [tg j x hx.2]
    refine hθp _ ⟨?_, ?_⟩
    · simpa using ha.decomposition_conj_mem_inertia (inv_mem (hgs j).1) hx.1
    · simpa using har.nor (gs j)⁻¹ (kpL (inv_mem (hgs j).2)) x hx.2
  · have gnot : (gs j)⁻¹ * gs i ∉ Gal M := fun hg => hij (uniq (σ i) (σL i) j i (by
      have := mul_mem (mul_mem (ms j) hg) (inv_mem (ms i))
      convert this using 1; group) (by simp)).symm
    have globalLocalStatement_holds : (gs j)⁻¹ * gs i ∈ loc L P := mul_mem (inv_mem (hgs j)) (hgs i)
    obtain ⟨h', hh', hne⟩ := w4 _ globalLocalStatement_holds gnot
    have h0M : gs i * h' * (gs i)⁻¹ ∈ Gal Mt := har.nor _ (kpL (hgs i).2) h' hh'.2
    refine ⟨gs i * h' * (gs i)⁻¹, ⟨ha.decomposition_conj_mem_inertia (hgs i).1 hh'.1, h0M⟩, ?_⟩
    rw [tg i _ h0M, tg j _ h0M, show (gs i)⁻¹ * (gs i * h' * (gs i)⁻¹) * gs i = h' by group,
      show (gs j)⁻¹ * (gs i * h' * (gs i)⁻¹) * gs j = (gs j)⁻¹ * gs i * h' * ((gs j)⁻¹ * gs i)⁻¹ by group]
    exact fun e => hne e.symm
  · have gl : gs i * (gs j)⁻¹ ∈ loc L P := mul_mem (hgs i) (inv_mem (hgs j))
    have hm : (σ i)⁻¹ * (gs i * (gs j)⁻¹) * σ j ∈ Gal M := by
      have := mul_mem (ms i) (inv_mem (ms j))
      convert this using 1; group
    obtain ⟨i₀, hi₀⟩ := col _ gl.2 j
    have en : (red W (gs i * (gs j)⁻¹)).val i j ≠ 0 := by
      rw [redW _ gl.2, if_pos hm]
      exact (residue_ne_zero_iff_isUnit _).2 (Units.isUnit _)
    obtain rfl : i = i₀ := by by_contra e; exact en (hi₀ i e)
    exact ⟨_, gl, en, hi₀⟩
  · have memMt : ∀ g ∈ loc L P, g ∈ Gal M → g ∈ loc Mt P := fun g hg hM =>
      ⟨hg.1, by rw [har.cap]; exact ⟨hM, wL hg⟩⟩
    let S := (loc Mt P).subgroupOf (loc L P)
    let f : Fin c → ↥(loc L P) ⧸ S := fun j => QuotientGroup.mk ⟨gs j, hgs j⟩
    have fb : Function.Bijective f := by
      constructor
      · intro i j h
        have h1 := QuotientGroup.eq.1 h
        have h2 : (gs i)⁻¹ * gs j ∈ loc Mt P := h1
        exact uniq (σ j) (σL j) i j (by
          have := mul_mem (mul_mem (ms i) (MtM h2.2)) (inv_mem (ms j))
          convert this using 1; group) (by simp)
      · intro x
        obtain ⟨⟨g, hg⟩, rfl⟩ := QuotientGroup.mk_surjective x
        obtain ⟨j, hj, -⟩ := har.rep g hg.2
        refine ⟨j, QuotientGroup.eq.2 ?_⟩
        show (gs j)⁻¹ * g ∈ loc Mt P
        refine memMt _ (mul_mem (inv_mem (hgs j)) hg) ?_
        have := mul_mem (inv_mem (ms j)) hj
        convert this using 1; group
    rw [Subgroup.relIndex, Subgroup.index, ← Nat.card_eq_of_bijective f fb, Nat.card_fin]
end W
end PolarisedDeformation.hp
end
end
