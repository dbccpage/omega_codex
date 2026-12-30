import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.KummerCocycles
noncomputable section
namespace ArtinSoluble
open Filter Topology
variable {p : ℕ}

def Place.Rel (p : ℕ) (x y : 𝔾 p × (ℕ → QPlace)) : Prop :=
  ∃ s : ℕ → GQ, (∀ᶠ m in NatHyperfilter, s m • x.2 m = y.2 m) ∧
    x.1⁻¹ * y.1 * ofSeq p s ∈ limSub p fun m => (x.2 m).D

def Place (p : ℕ) : Type := Quot (Place.Rel p)

instance : MulAction (𝔾 p) (Place p) where
  smul g := Quot.map (fun x => (g * x.1, x.2)) fun x y ⟨s, h, h'⟩ =>
    ⟨s, h, by simpa [mul_assoc] using h'⟩
  one_smul := by rintro ⟨x⟩; exact congrArg (Quot.mk _) (Prod.ext (one_mul _) rfl)
  mul_smul := by rintro a b ⟨x⟩; exact congrArg (Quot.mk _) (Prod.ext (mul_assoc _ _ _) rfl)

namespace Place

protected def ofSeq (p : ℕ) (v : ℕ → QPlace) : Place p := Quot.mk _ (1, v)

theorem exists_eq_smul_ofSeq (w : Place p) : ∃ (g : 𝔾 p) (v : ℕ → QPlace), w = g • Place.ofSeq p v := by
  obtain ⟨g, v⟩ := w
  exact ⟨g, v, congrArg (Quot.mk _) (Prod.ext (mul_one g).symm rfl)⟩

def char (w : Place p) : Germ (NatHyperfilter : Filter ℕ) ℕ := ↑(fun m => ((Quot.out w).2 m).char)

def D (w : Place p) : Subgroup (𝔾 p) := MulAction.stabilizer (𝔾 p) w

def I (w : Place p) : Subgroup (𝔾 p) :=
  (limSub p fun m => ((Quot.out w).2 m).I).comap (MulAut.conj (Quot.out w).1⁻¹).toMonoidHom

def IsFrobQ (w : Place p) (φ : 𝔾 p) : Prop :=
  ∃ (g : 𝔾 p) (v : ℕ → QPlace) (s : ℕ → GQ), w = g • Place.ofSeq p v ∧
    (∀ m, (v m).IsFrob (s m)) ∧ (g * ofSeq p s * g⁻¹)⁻¹ * φ ∈ w.I

def tame [Fact p.Prime] (w : Place p) : 𝔾 p → ℤ_[p] :=
  limFun p fun m => Qb.kummer p (Quot.out w.char m)

namespace Aux
variable {v v' : ℕ → QPlace} {s : ℕ → GQ} {d x g : 𝔾 p}

theorem inv (h : ∀ᶠ m in NatHyperfilter, s m • v m = v' m) : ∀ᶠ m in NatHyperfilter, s⁻¹ m • v' m = v m :=
  h.mono fun _ h => inv_smul_eq_iff.2 h.symm
theorem conj_mem_limSub_decomposition (h : ∀ᶠ m in NatHyperfilter, s m • v m = v' m) (hd : d ∈ limSub p fun m => (v m).D) :
    ofSeq p s * d * (ofSeq p s)⁻¹ ∈ limSub p fun m => (v' m).D :=
  conj_mem_limSub (h.mono fun m h x hx => by rw [← h, QPlace.mem_D_smul]; simpa [mul_assoc] using hx) hd
theorem conj_mem_limSub_inertia (h : ∀ᶠ m in NatHyperfilter, s m • v m = v' m) (hd : d ∈ limSub p fun m => (v m).I) :
    ofSeq p s * d * (ofSeq p s)⁻¹ ∈ limSub p fun m => (v' m).I :=
  conj_mem_limSub (h.mono fun m h x hx => by rw [← h, QPlace.mem_I_smul]; simpa [mul_assoc] using hx) hd
theorem normal (hd : d ∈ limSub p fun m => (v m).D) (hx : x ∈ limSub p fun m => (v m).I) :
    d * x * d⁻¹ ∈ limSub p fun m => (v m).I :=
  limSub_subset ((isClosed_limSub _).preimage (f := fun d => d * x * d⁻¹) (by fun_prop))
    (fun _ hs => conj_mem_limSub_inertia (.of_forall hs) hx) hd

theorem equiv : Equivalence (Place.Rel p) where
  refl x := ⟨1, by simp, by simp⟩
  symm := fun ⟨s, h, d⟩ => ⟨s⁻¹, inv h, by simpa [mul_assoc] using conj_mem_limSub_decomposition h (inv_mem d)⟩
  trans := fun ⟨s, h, d⟩ ⟨t, h', d'⟩ => ⟨t * s, (h.and h').mono fun m h => by simp [mul_smul, h.1, h.2],
    by simpa [mul_assoc] using mul_mem d (conj_mem_limSub_decomposition (inv h) d')⟩

theorem smul_ofSeq : g • Place.ofSeq p v = Quot.mk _ (g, v) := congrArg (Quot.mk _) (Prod.ext (mul_one g) rfl)
theorem eq_iff : g • Place.ofSeq p v = x • Place.ofSeq p v' ↔ Place.Rel p (g, v) (x, v') := by
  rw [smul_ofSeq, smul_ofSeq]; exact equiv.quot_mk_eq_iff _ _
theorem rel_out (g : 𝔾 p) (v : ℕ → QPlace) : Place.Rel p (g, v) (Quot.out (g • Place.ofSeq p v : Place p)) :=
  (equiv.quot_mk_eq_iff _ _).1 (smul_ofSeq.symm.trans (Quot.out_eq _).symm)

theorem char_eq (g : 𝔾 p) (v : ℕ → QPlace) : (g • Place.ofSeq p v).char = ↑(fun m => (v m).char) := by
  obtain ⟨s, h, -⟩ := rel_out g v
  exact Germ.coe_eq.2 (h.mono fun m h => (congrArg QPlace.char h).symm.trans (QPlace.char_smul _ _))

theorem rel_I (a b) (r : Place.Rel p a b) (hx : a.1⁻¹ * x * a.1 ∈ limSub p fun m => (a.2 m).I) :
    b.1⁻¹ * x * b.1 ∈ limSub p fun m => (b.2 m).I := by
  obtain ⟨s, h, hd⟩ := r
  have h1 := normal (v := a.2) (Subgroup.inv_mem _ hd) hx
  have h2 := conj_mem_limSub_inertia h h1
  simpa [mul_assoc] using h2

theorem mem_I_out (w : Place p) :
    x ∈ w.I ↔ (Quot.out w).1⁻¹ * x * (Quot.out w).1 ∈ limSub p fun m => ((Quot.out w).2 m).I := by
  unfold I
  generalize Quot.out w = a
  rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]

theorem mem_I : x ∈ (g • Place.ofSeq p v).I ↔ g⁻¹ * x * g ∈ limSub p fun m => (v m).I := by
  have r := rel_out g v
  have h := (mem_I_out (x := x) _).trans (Iff.intro (rel_I _ _ (equiv.symm r)) (rel_I _ _ r))
  dsimp only at h
  exact h

theorem char_smul (g : 𝔾 p) (w : Place p) : (g • w).char = w.char := by
  obtain ⟨a, v, rfl⟩ := w.exists_eq_smul_ofSeq
  rw [smul_smul, char_eq, char_eq]
theorem mem_I_smul {w : Place p} : x ∈ (g • w).I ↔ g⁻¹ * x * g ∈ w.I := by
  obtain ⟨a, v, rfl⟩ := w.exists_eq_smul_ofSeq
  simp [smul_smul, mem_I, mul_assoc]
theorem mem_D_smul {w : Place p} : x ∈ (g • w).D ↔ g⁻¹ * x * g ∈ w.D := by
  simp [D, mul_smul, inv_smul_eq_iff]

theorem tame_eq [Fact p.Prime] (g : 𝔾 p) (v : ℕ → QPlace) :
    (g • Place.ofSeq p v).tame = limFun p fun m => Qb.kummer p (v m).char := by
  have h : ∀ᶠ m in NatHyperfilter, Quot.out (g • Place.ofSeq p v).char m = (v m).char :=
    Germ.coe_eq.1 ((Quot.out_eq _).trans (char_eq g v))
  funext x
  unfold tame limFun
  congr 1; funext s
  exact ultralimit_congr₂ (h.mono fun m h => by simp only [h])
end Aux

theorem ofSeq_congr {v v' : ℕ → QPlace} (h : ∀ᶠ m in NatHyperfilter, v m = v' m) :
    Place.ofSeq p v = Place.ofSeq p v' := Quot.sound ⟨1, by simpa using h, by simp⟩
theorem ofSeq_smul (s : ℕ → GQ) (v : ℕ → QPlace) :
    ofSeq p s • Place.ofSeq p v = Place.ofSeq p fun m => s m • v m := Quot.sound ⟨s, by simp, by simp⟩
theorem char_ofSeq (v : ℕ → QPlace) : (Place.ofSeq p v).char = ↑(fun m => (v m).char) := by
  simpa using Aux.char_eq (1 : 𝔾 p) v
theorem D_ofSeq (v : ℕ → QPlace) : (Place.ofSeq p v).D = limSub p fun m => (v m).D := by
  ext g
  have := Aux.eq_iff (g := 1) (x := g) (v := v) (v' := v)
  rw [one_smul, eq_comm] at this
  refine this.trans ⟨fun ⟨s, h, d⟩ => ?_, fun h => ⟨1, by simp, by simpa using h⟩⟩
  simpa using mul_mem d (inv_mem (ofSeq_mem_limSub (U := fun m => (v m).D) h))
theorem I_ofSeq (v : ℕ → QPlace) : (Place.ofSeq p v).I = limSub p fun m => (v m).I := by
  ext x; simpa using Aux.mem_I (g := 1) (x := x) (v := v)
theorem isFrobQ_ofSeq {v : ℕ → QPlace} {s : ℕ → GQ} (h : ∀ m, (v m).IsFrob (s m)) :
    (Place.ofSeq p v).IsFrobQ (ofSeq p s) := ⟨1, v, s, by simp, h, by simp⟩
theorem tame_ofSeq [Fact p.Prime] (v : ℕ → QPlace) (s : ℕ → GQ) :
    (Place.ofSeq p v).tame (ofSeq p s) = ulim fun m => Qb.kummer p (v m).char (s m) := by
  rw [← one_smul (𝔾 p) (Place.ofSeq p v), Aux.tame_eq]
  exact (Qb.limFun_kummer_spec _ fun m => (v m).char_prime).2 s

attribute [irreducible] Place.I Place.char

end Place
end ArtinSoluble
