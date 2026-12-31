import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Wreath.GlobalExtension
namespace ArtinSoluble.L.Purity₂.Fields
variable {p : ℕ} [Fact p.Prime] {C : Type} [NormedField C] (Z : Fields p C) {L : Subgroup (𝔾 p)} {v : Place p}

theorem exists_tower (hL : Z.Ok L) : ∃ (S : _) (c : 𝔾 p → ℤ_[p]), IsLevel Z.K S ∧ IsHom L S c ∧ (∀ w ∈ pPlaces p, ∃ g ∈ w.D ⊓ L, c g = 1) ∧
    ∀ n : ℕ, ∃ N, Z.Ok N ∧ ∀ g, g ∈ N ↔ g ∈ L ∧ (p : ℤ_[p]) ^ n ∣ c g := by
  obtain ⟨v, hv⟩ : (pPlaces p).Nonempty := by
    obtain ⟨I, a, b, -⟩ := (PadicHodge.trans p).ind (IsAlgClosed.lift : Qb →ₐ[ℚ] PadicAlgCl p).toRingHom
    obtain ⟨q, e⟩ : ∃ q : QPlace, q.char = p := ⟨⟨I, a⟩, QPlace.char_eq_of_mem Fact.out b⟩
    exact ⟨.ofQ p q, (Place.char_ofSeq _).trans (by rw [e]; rfl)⟩
  obtain ⟨S, a, _, _, w, ρ, lS, ha, -, -, -, loc, onto, ok⟩ := WreathDefect.exists_pair Z hL hv
  have H : WreathDefect.Hom L a := ha.1
  refine ⟨S, a, lS, ha, fun w m => (onto w m 1 0).imp fun _ h => ⟨h.1, h.2.1⟩, fun n => ?_⟩
  obtain ⟨N, o, pg, mem⟩ := H.exists_sub' ha.2 (Z.isOpen hL) n
  refine ⟨N, ok N o ⟨fun g m => ((mem g).1 m).1, fun g hg x m => ?_⟩ pg (WreathDefect.nonSplit_of fun l hl => ?_)
    fun j i g m => ((loc j).tower i g m n).imp fun x h => ⟨h.1.1, (mem x).2 ⟨h.1.2, h.2.1⟩, h.2.2⟩, mem⟩
  · rw [mem] at m ⊢; exact ⟨mul_mem (mul_mem hg m.1) (inv_mem hg), by rw [H.conj hg m.1]; exact m.2⟩
  obtain ⟨g, m, e, -⟩ := onto v hv (-a l) 0
  exact ⟨g, m.1, (mem _).2 ⟨mul_mem hl m.2, by simp [H l hl g m.2, e]⟩⟩

variable (L v) in
structure Wreath where
  S : Set (Place p)
  level : IsLevel Z.K S
  a : 𝔾 p → ℤ_[p]
  c : 𝔾 p → ℤ_[p]
  a_hom : IsHom L S a
  c_hom : IsHom L S c
  onto : ∀ w ∈ pPlaces p, ∀ s t, ∃ g ∈ w.D ⊓ L, a g = s ∧ c g = t
  L₁ : Subgroup (𝔾 p)
  L₂ : Subgroup (𝔾 p)
  mem₁ : ∀ g, g ∈ L₁ ↔ g ∈ L ∧ (p : ℤ_[p]) ∣ a g
  mem₂ : ∀ g, g ∈ L₂ ↔ g ∈ L ∧ (p : ℤ_[p]) ∣ c g
  y : 𝔾 p → ℤ_[p]
  y_hom : IsHom L₁ S y
  y_triv : TrivAt L₁ (pPlaces p \ v.prime L) y
  cone : ∀ S' (y' Y : 𝔾 p → ℤ_[p]), IsLevel Z.K S' → IsHom L₁ S' y' → TrivAt L₁ (pPlaces p \ v.prime L) y' → Y = y + p • y' →
    (∃ g ∈ v.D ⊓ (L₁ ⊓ L₂), Y g = 1 ∧ ∀ l ∈ L, l ∉ L₁ → Y (l * g * l⁻¹) = 0) ∧
    ∀ n : ℕ, ∃ N, Z.Ok N ∧ Galois N L ∧ NonSplit N L v ∧ (∃ m, N.relIndex L = p ^ m) ∧
      ∀ g, g ∈ N ↔ g ∈ L₁ ⊓ L₂ ∧ ∀ l ∈ L, (p : ℤ_[p]) ^ n ∣ Y (l * g * l⁻¹)

open WreathDefect PadicInt in
theorem exists_wreath (hL : Z.Ok L) (hv : v ∈ pPlaces p) : Nonempty (Z.Wreath L v) := by
  obtain ⟨S, a, c, _, w, ρ, lS, ha, hc, re, ⟨j, rfl⟩, loc, onto, ok⟩ := WreathDefect.exists_pair Z hL hv
  have A := WreathDefect.Hom.map ha.1 toZMod
  have B := WreathDefect.Hom.map hc.1 toZMod
  obtain ⟨oA, m₁, iA⟩ := WreathDefect.Hom.open_ker ha.1 ha.2 (Z.isOpen hL)
  obtain ⟨M, oM, ⟨m₂, iM⟩, mM⟩ := (WreathDefect.Hom.mono hc.1 A.galois.1).exists_sub' (hc.2.mono A.galois.1) oA 1
  obtain rfl : M = A.ker ⊓ B.ker := Subgroup.ext fun g => (mM g).trans (and_congr_right fun m => by rw [pow_one, ← red_eq_zero]; exact (and_iff_right m.1).symm)
  have kA (j) : ((loc j).ha.1.map toZMod).ker = (w j).D ⊓ A.ker := Subgroup.ext fun _ => and_assoc
  have kB (j) : ((loc j).hc.1.map toZMod).ker = (w j).D ⊓ B.ker := Subgroup.ext fun _ => and_assoc
  have ys (j) := (loc j).y
  simp only [kA, kB, ← inf_inf_distrib_left] at ys
  obtain ⟨γ, hγ, γ1, y₀, h₀, ne, gen⟩ := ys j
  obtain ⟨T, y, lT, hy, ey, ty⟩ := WreathDefect.extend Z oA (A.galois.1.trans (Z.reach hL).le) (fun _ : Unit => w j) (fun _ => hv) (fun _ _ _ _ _ => rfl) fun _ => h₀
  replace ty : TrivAt A.ker (pPlaces p \ (w j).prime L) y := fun u m => ty u ⟨m.1, fun _ ⟨g, k, e⟩ => m.2 ⟨g, k.1, e⟩⟩
  refine ⟨_, lS.union lT.1, a, c, isHom_mono ha Set.subset_union_left, isHom_mono hc Set.subset_union_left, onto, A.ker, B.ker, fun _ => and_congr_right' red_eq_zero,
    fun _ => and_congr_right' red_eq_zero, y, isHom_mono hy Set.subset_union_right, ty, fun _ y' Y _ hy' ty' eY => ?_⟩
  have gM (g) (hg : g ∈ L) (x) (m : x ∈ A.ker ⊓ B.ker) : g * x * g⁻¹ ∈ A.ker ⊓ B.ker := ⟨A.galois.2 g hg x m.1, B.galois.2 g hg x m.2⟩
  have gal : Galois ((w j).D ⊓ (A.ker ⊓ B.ker)) ((w j).D ⊓ L) :=
    ⟨fun _ m => ⟨m.1, m.2.1.1⟩, fun g hg x m => ⟨(w j).D.mul_mem (mul_mem hg.1 m.1) (inv_mem hg.1), gM g hg.2 x m.2⟩⟩
  have red (x) (m : x ∈ (w j).D ⊓ (A.ker ⊓ B.ker)) (i) : toZMod (cj γ Y x i) = toZMod (cj γ y₀ x i) := by
    have := gal.2 _ (pow_mem hγ i.val) x m
    simp [cj, eY, ey () _ ⟨this.1, this.2.1⟩]
  obtain ⟨H, ct, eq, g₀, all⟩ := wreath A hγ (by simp [γ1]) inf_le_right (Y := Y) (fun x u z v => by simp [eY, hy.1 x u z v, hy'.1 x u z v]; ring)
    (eY ▸ hy.2.add (hy'.2.nsmul p)) gal (fun _ m => m.2.1) ((w j).isClosed_D.inter (Subgroup.isClosed_of_isOpen _ oM)) (ne.imp fun x h => by simpa only [red x h.1] using h)
  refine ⟨(all (Pi.single 0 1)).imp fun g ⟨m, e, _⟩ => ⟨m, by simpa [e, WreathDefect.Hom.one ha.1] using eq 1 L.one_mem g m.2.1, fun l hl n => by
    rw [eq l hl g m.2.1, e, Pi.single_eq_of_ne fun z => n ⟨hl, z⟩, Nat.cast_zero]⟩, fun n => ?_⟩
  obtain ⟨N, oN, ⟨m₃, iN⟩, mN⟩ := (H.mono (E := A.ker ⊓ B.ker) inf_le_left).exists_sub (ct.mono fun _ m => m.1) oM n
  have mem (g) : g ∈ N ↔ g ∈ A.ker ⊓ B.ker ∧ ∀ l ∈ L, (p : ℤ_[p]) ^ n ∣ Y (l * g * l⁻¹) :=
    (mN g).trans (and_congr_right fun m => ⟨fun h l hl => eq l hl g m.1 ▸ h _, fun h i => h _ (L.pow_mem hγ.2 _)⟩)
  have le : N ≤ A.ker ⊓ B.ker := fun g m => ((mN g).1 m).1
  have gN : Galois N L := ⟨fun _ m => (le m).1.1, fun g hg x m => (mem _).2 ⟨gM g hg x (le m), fun l hl => by simpa [mul_assoc] using ((mem x).1 m).2 _ (mul_mem hl hg)⟩⟩
  have pg : ∃ m, N.relIndex L = p ^ m := ⟨m₃ + m₂ + m₁, by
    rw [pow_add, pow_add, ← iN, ← iM, ← iA, Subgroup.relIndex_mul_relIndex _ _ _ le inf_le_left, Subgroup.relIndex_mul_relIndex _ _ _ (le.trans inf_le_left) A.galois.1]⟩
  have fix (x) (m : x ∈ A.ker ⊓ B.ker) : ∃ g ∈ (w j).D ⊓ L, x * g ∈ N ∧ (∑ i, toZMod (cj γ Y x i) = 0 → ∀ i, ρ j i g = 0) := by
    choose k hk using fun i => WreathDefect.exists_nat (cj γ Y x i) (n + 1)
    obtain ⟨g, hg, e, r⟩ := all k
    refine ⟨g, gal.1 hg, (mN _).2 ⟨mul_mem m hg.2, fun i => by rw [H _ m.1 _ hg.2.1, Pi.add_apply, e]; exact (pow_dvd_pow _ n.le_succ).trans (hk i)⟩, fun z i => ?_⟩
    exact (r _ ((loc j).hρ i)).trans (mul_eq_zero_of_left (by
      simpa [Finset.sum_add_distrib, z] using Fintype.sum_eq_zero _ fun i => red_eq_zero.2 ((dvd_pow_self _ n.succ_ne_zero).trans (hk i))) _)
  have ns : NonSplit N L (w j) := nonSplit_of fun l hl => by
    obtain ⟨g, m, e, e'⟩ := onto _ hv (-a l) (-c l)
    obtain ⟨g', m', k, -⟩ := fix (l * g) ⟨⟨mul_mem hl m.2, by simp [ha.1 l hl g m.2, e]⟩, mul_mem hl m.2, by simp [hc.1 l hl g m.2, e']⟩
    exact ⟨_, (mul_mem m m').1, mul_assoc l g g' ▸ k⟩
  refine ⟨N, ok N oN gN pg ns fun k i g m => ?_, gN, ns, pg, mem⟩
  obtain rfl | kj := eq_or_ne j k
  · obtain ⟨x, m, z, e⟩ := gen i g m
    obtain ⟨g', m', k, r⟩ := fix x m.2
    exact ⟨_, mul_mem m.1 m'.1, k, by rw [(loc j).hρ i _ (gal.1 m) _ m', r (by simpa only [red x m] using z), add_zero, e]⟩
  obtain ⟨_, -, -, _, -, -, gen⟩ := ys k
  obtain ⟨x, m, -, e⟩ := gen i g m
  refine ⟨x, m.1, (mem x).2 ⟨m.2, fun l hl => ?_⟩, e⟩
  have z {y : 𝔾 p → ℤ_[p]} (t : TrivAt A.ker (pPlaces p \ (w j).prime L) y) := t (l • w k)
    ⟨Place.smul_mem_pPlaces.2 (re.1 k), fun ⟨g, hg, e⟩ => kj (re.3 j k _ (mul_mem (inv_mem hl) hg) (by simp [mul_smul, e]))⟩ (l * x * l⁻¹)
    (Place.mem_D_smul.2 (by simpa [mul_assoc] using m.1)) (gM l hl x m.2).1
  simp [eY, z ty, z ty']

end ArtinSoluble.L.Purity₂.Fields
