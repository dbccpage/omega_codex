import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.Shapiro.Global
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.Defs
noncomputable section
namespace ArtinSoluble.C.Mix.HolomorphicIdentity
open Filter Lines
open PadicHodge (Qp Γ epsL)
open scoped SpreadingBranches

variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K L : LimitField p} {S T : Set (Place p)} {F : Z.Flip B} {τ : GQ}

open Classical in
theorem shapiro {ν ι : Type} [Fintype ν] [DecidableEq ν] [Nonempty ν] [Fintype ι] [DecidableEq ι] (ind : F.Induces τ) (fixed : IsFixedField K.toSubgroup)
    (le : K ≤ L) (lek : ∀ g ∈ L, toAbsoluteGalois p g ∈ F.k) (hS : IsLevel L S) (unr : UnramOutside L K S) (fr : Frame (.flip F τ) K) {ψ : Z.Twist K}
    (pt : IsPt S ψ) (hyp : fr.Hyp (B.P false) ψ) {V : MatRep L.toSubgroup ν (Qp p)} (s : ν → L.toSubgroup) (d : ν → (Qp p)ˣ)
    (hV : ∀ g i j, V g i j = if h : ((s i)⁻¹ * g * s j).1 ∈ K then ↑(d i / d j * ψ ⟨_, h⟩) else 0) (reg : Regular V S B)
    {Q : ι → Marked p} {ℓ : ι → ν → Qp p} (new : IsNew L S Q) (line : ∀ i, IsLineMat 1 (V (inK _ (Q i).φ)) (ℓ i) 0 0) :
    ∃ (S' : Set (Place p)) (Q' : ι → Marked p) (e : ι → ℕ), IsLevel K S' ∧ S ⊆ S' ∧ IsNew K S' Q' ∧ S' ∪ primes K Q' = S ∪ primes L Q ∧
      (∀ i, ∃ g ∈ L, (Q' i).τ = g * (Q i).τ * g⁻¹ ∧ (Q' i).φ = g * (Q i).φ ^ e i * g⁻¹) ∧ (∀ i, ψ (inK _ (Q' i).φ) = 1) ∧ Reg S' fr ψ ∧
      ∀ D, IsNum (.ofChar ψ.toMonoidHom) (rankOneFlipCocycles S' (S ∪ primes L Q) fr ψ) Q' 1 D →
        IsNum V (flipCocycles F τ V S (S ∪ primes L Q)) Q ℓ fun J => D J * ∏ i ∈ Jᶜ, (e i : 𝕌 p) := by
  obtain ⟨π, v, r, I⟩ := Shapiro₂.exists_ind le s d hV
  choose Q' e a l hl e0 a0 deep hw gen one other val using fun i => Shapiro₂.exists_prime I hS unr pt (new.deep i) (new.not_mem i) (line i)
  have hT := hS.union (isPrimeSet_primes L Q)
  have sub : primes K Q' ⊆ primes L Q := Set.iUnion_mono fun i _ ⟨g, m, h⟩ => ⟨_, L.mul_mem (le m) (hl i), by rwa [mul_smul, ← hw]⟩
  have out : ∀ i, (Q' i).w ∉ S := fun i => hw i ▸ mt (hS.stable.smul_mem_iff (hl i)).1 (new.not_mem i)
  have SS : S ⊆ (S ∪ primes L Q) \ primes K Q' := fun w m => ⟨.inl m, fun h => by
    obtain ⟨i, g, k, rfl⟩ := Set.mem_iUnion.1 h; exact out i ((hS.stable.smul_mem_iff (le k)).1 m)⟩
  have other : ∀ w ∈ ((S ∪ primes L Q) \ primes K Q') \ S, w.IsDeep K ∧ ∃ g : K.toSubgroup, ↑g ∈ w.D ∧ ψ g ≠ 1 := fun w m => by
    obtain ⟨i, g, k, rfl⟩ := Set.mem_iUnion.1 (m.1.1.resolve_left m.2)
    exact ⟨((new.deep i).deep.smul k).mono le, other i _ ⟨g, k, rfl⟩ fun h => m.1.2 (Set.mem_iUnion.2 ⟨i, h⟩)⟩
  refine ⟨_, Q', e, ⟨(hT.1.mono le).diff (isPrimeSet_primes K Q').1, hS.2.trans SS⟩, SS, ⟨deep,
    fun i h => h.2 (Set.mem_iUnion.2 ⟨i, 1, one_mem _, one_smul _ _⟩), fun i j g m h =>
    new.inj i j _ (L.mul_mem (L.inv_mem (hl j)) (L.mul_mem (le m) (hl i))) (by rw [mul_smul, mul_smul, ← hw, h, hw, inv_smul_smul])⟩,
    Set.diff_union_of_subset (sub.trans Set.subset_union_right), fun i => ⟨_, hl i, gen i⟩, one,
    Shapiro₂.reg_of I fixed ind reg fr fun w m => (other w m).2, fun D num => ?_⟩
  generalize (S ∪ primes L Q) \ primes K Q' = S' at SS other num
  have st : strict F S = etale (.flip F τ) S := congrArg (S \ ·) (by ext; simp only [Shapiro₂.conn_eq ind, above, Z.Flip.mix, Set.mem_union, Set.mem_setOf_eq, or_and_right, exists_or])
  have coc : ∀ h ∈ flipCocycles F τ V S (S ∪ primes L Q), Shapiro₂.Coc L.toSubgroup (Shapiro₂.act V) fun g => h (inK _ g) :=
    fun h m => Shapiro₂.cocycle_inK_iff.2 (mem_contCocycles.1 m.1.1).mul
  have key : ∀ h : L.toSubgroup → ν → Qp p, (Shapiro₂.Coc L.toSubgroup (Shapiro₂.act V) fun g => h (inK _ g)) →
      (h ∈ flipCocycles F τ V S (S ∪ primes L Q) ↔ Shapiro₂.sh K h π ∈ rankOneFlipCocycles S' (S ∪ primes L Q) fr ψ) := fun h z => by
    have k := Shapiro₂.cocycles_iff I hS unr pt z hT.stable Set.subset_union_left
    refine (and_assoc.trans (Iff.trans (and_congr_right fun m => ?_) (and_congr_left' k))).trans and_assoc.symm
    have c := mem_contCocycles.1 (k.1 m)
    have mul := fun a b => congrFun (c.mul a b) ()
    simp only [Pi.add_apply, Shapiro₂.lin_char] at mul
    refine and_congr ?_ ((Shapiro₂.locCond_iff I fixed ind lek (continuous_pi fun i => P.continuous_dual (mem_contCocycles.1 m).cont (.proj i)) z).trans
      (Shapiro₂.frame_iff (c := (Shapiro₂.sh K h π · ())) ind (fun g m => lek g (le m)) fr hyp (P.continuous_dual c.cont (.proj ())) mul).symm)
    rw [st]
    refine ⟨fun H w m => ?_, fun H w m => Shapiro₂.triv_up I z w.D fun l hl =>
      have m := ((primeSet_etale (Typ.good_flip F ind) lek hS).stable.smul_mem_iff hl).2 m
      (H _ ⟨SS m.1, m.2⟩).imp fun x e g k => e g (Place.mem_D_smul.2 k)⟩
    by_cases s : w ∈ S
    · exact Shapiro₂.triv_down I w.D (H w ⟨s, m.2⟩)
    obtain ⟨dp, g, a, n⟩ := other w ⟨m.1, s⟩
    refine ⟨fun _ => Shapiro₂.sh K h π g () / (ψ g - 1), fun k b => funext fun _ => ?_⟩
    have n : (ψ g : Qp p) - 1 ≠ 0 := sub_ne_zero.2 (mt Units.val_eq_one.1 n)
    have := mul g k
    rw [show g * k = k * g from Subtype.ext (dp.commute ⟨a, g.2⟩ ⟨b, k.2⟩), mul] at this
    rw [Pi.sub_apply, Shapiro₂.lin_char]; field_simp; linear_combination -this
  have cob : ∀ h : L.toSubgroup → ν → Qp p, (Shapiro₂.Coc L.toSubgroup (Shapiro₂.act V) fun g => h (inK _ g)) →
      (h ∈ LinearMap.range (cobd V.lin) ↔ Shapiro₂.sh K h π ∈ LinearMap.range (cobd (MatRep.ofChar ψ.toMonoidHom).lin)) := fun h z =>
    ⟨fun ⟨x, e⟩ => (Shapiro₂.triv_down I ⊤ ⟨x, fun g _ => (congrFun e g).symm⟩).imp fun _ e => funext fun g => (e g trivial).symm,
      fun ⟨x, e⟩ => (Shapiro₂.triv_up I z ⊤ fun _ _ => ⟨x, fun g _ => (congrFun e g).symm⟩).imp fun _ e => funext fun g => (e g trivial).symm⟩
  have val : ∀ h : L.toSubgroup → ν → Qp p, (Shapiro₂.Coc L.toSubgroup (Shapiro₂.act V) fun g => h (inK _ g)) → ∀ J i,
      sf L Q ℓ h (Charts.sel J i) = a i * (if i ∈ Jᶜ then (e i : Qp p) else 1) * sf K Q' 1 (Shapiro₂.sh K h π) (Charts.sel J i) := fun h z J i => by
    by_cases m : i ∈ J <;> simp [Charts.sel, m, val i h z]
  refine ⟨fun J => ?_, fun h m J J' => ?_⟩
  · rw [mul_ne_zero_iff_right (Finset.prod_ne_zero_iff.2 fun i _ => Nat.cast_ne_zero.2 (e0 i)), num.zero]
    refine ⟨fun H h m z => (cob h (coc h m)).2 (H _ ((key h (coc h m)).1 m) fun i => ?_), fun H c m o => ?_⟩
    · exact eq_zero_of_ne_zero_of_mul_left_eq_zero (by split_ifs <;> simp [a0, e0]) ((val h (coc h m) J i).symm.trans (z i))
    obtain ⟨h, z, E⟩ := I.exists_cocycle_shapiro_eq (c := fun g => c (inK _ g) ()) fun a x b y => by
      rw [Shapiro₂.inK_mul x y, (mem_contCocycles.1 m.1.1).mul, Pi.add_apply, Shapiro₂.lin_char]
    obtain rfl : Shapiro₂.sh K (fun g : L.toSubgroup => h g) π = c := funext₂ fun g _ => by simpa [Shapiro₂.sh, inK_of_mem (I.le g.2)] using E g g.2
    have z := (Shapiro₂.cocycle_inK_iff (V := V) (h := fun g => h g)).2 fun a b => (z a a.2 b b.2).trans (congrArg _ (Shapiro₂.act_coe _ _))
    exact (cob (h ·) z).1 (H _ ((key (h ·) z).2 m) fun i => by rw [val (h ·) z, o, mul_zero])
  have : ∀ J, (Matrix.of fun i j => sf L Q ℓ (h j) (Charts.sel J i)).det =
      (∏ i, a i) * (∏ i ∈ Jᶜ, (e i : Qp p)) * (Matrix.of fun i j => sf K Q' 1 (Shapiro₂.sh K (h j) π) (Charts.sel J i)).det := fun J => by
    rw [← Fintype.prod_ite_mem Jᶜ, ← Finset.prod_mul_distrib, ← Matrix.det_mul_column]
    simp only [val _ (coc _ (m _)), Matrix.of_apply]
  simp only [this, map_mul, map_prod, map_natCast]
  linear_combination ((∏ i, emb (a i)) * (∏ i ∈ Jᶜ, (e i : 𝕌 p)) * ∏ i ∈ J'ᶜ, (e i : 𝕌 p)) *
    num.ratio (fun j => Shapiro₂.sh K (h j) π) (fun j => (key _ (coc _ (m j))).1 (m j)) J J'

end ArtinSoluble.C.Mix.HolomorphicIdentity
