#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Gaussian(pub i32, pub i32);

impl Gaussian {
    pub fn add(self, other: Self) -> Self {
        Self(self.0 + other.0, self.1 + other.1)
    }

    pub fn times(self, other: Self) -> Self {
        Self(
            self.0 * other.0 - self.1 * other.1,
            self.1 * other.0 + self.0 * other.1,
        )
    }

    pub fn norm_squared(self) -> i32 {
        self.0 * self.0 + self.1 * self.1
    }
}
